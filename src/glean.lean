import Lean.Elab.Frontend
import Std.Data.HashMap
import model
import history
import worker

open Lean Lean.Language Lean.Language.Lean
open leanonme.jolt_spec leanonme.cavity_core
namespace Glean

structure Frame where
  snap? : Option InitialSnapshot
  source : String
  address : Address
  parent : Address
  errors : Nat
  messages : Array Json

structure MemoEntry where
  snap : InitialSnapshot
  errors : Nat
  messages : Array Json
  hasMessages : Bool

structure Session where
  frames : Array Frame := #[]
  cursor : Cursor := origin
  memo : Std.HashMap UInt64 (List (String × MemoEntry)) := {}
  lru : Array Nat := #[]
  snapRing : Array Nat := #[]
  maxSnapshots : Option Nat := none

private def snapRingCap : Nat := 16

private def pushSnapRing (ring : Array Nat) (idx : Nat) : Array Nat :=
  let r := (ring.filter (· != idx)).push idx
  if r.size <= snapRingCap then r else r.extract (r.size - snapRingCap) r.size

def current (s : Session) : Option Frame :=
  s.frames[s.cursor.particle.w0.toNat - 1]?.filter fun _ => s.cursor.particle.w0 != 0

private def nearestSnap (s : Session) (text : String) : Option InitialSnapshot := Id.run do
  let mut best : Option InitialSnapshot := (current s).bind (·.snap?)
  let mut bestScore : USize := match best with
    | some sn => Glean.Editor.commonBytes sn.ictx.inputString text
    | none => 0
  for idx in s.snapRing do
    if let some f := s.frames[idx]? then
      if let some sn := f.snap? then
        let sc := Glean.Editor.commonBytes sn.ictx.inputString text
        if best.isNone || sc > bestScore then
          best := some sn
          bestScore := sc
  return best

private def lookupMemo (s : Session) (text : String) (wantMsgs : Bool) : Option MemoEntry :=
  match selectMemo text (s.memo.getD (hash text) []) with
  | some e => if !wantMsgs || e.hasMessages then some e else none
  | none => none

private def insertMemo (s : Session) (text : String) (e : MemoEntry) :
    Std.HashMap UInt64 (List (String × MemoEntry)) :=
  -- When bounded snapshots are enabled, cap memo bucket entries to keep RSS flat.
  let h := hash text
  let base := match s.maxSnapshots with
    | some k => if s.memo.size >= max 4 (k * 2) then {} else s.memo
    | none => s.memo
  let cur := (base.getD h []).filter (fun p => p.1 != text)
  base.insert h ((text, e) :: cur)

private def collectDiagnostics (snap : InitialSnapshot) (wantMsgs : Bool) :
    IO (Nat × Array Json) := do
  let mut messages := #[]
  let mut errors := 0
  for node in (toSnapshotTree snap).getAll do
    for msg in node.diagnostics.msgLog.toArray do
      if msg.severity == .error then errors := errors + 1
      if wantMsgs then
        messages := messages.push (← msg.toJson)
  return (errors, messages)

private def touchLru (s : Session) (idx : Nat) : Array Frame × Array Nat × Array Nat := Id.run do
  let mut ring := pushSnapRing s.snapRing idx
  match s.maxSnapshots with
  | none => (s.frames, s.lru, ring)
  | some limit =>
    let cap := max 1 limit
    let lru' := (s.lru.filter (· != idx)).push idx
    if lru'.size <= cap then
      (s.frames, lru', ring)
    else
      let evictCount := lru'.size - cap
      let mut frames := s.frames
      for i in [:evictCount] do
        let evIdx := lru'[i]!
        if let some fr := frames[evIdx]? then
          frames := frames.set! evIdx { fr with snap? := none }
        ring := ring.filter (· != evIdx)
      (frames, lru'.extract evictCount lru'.size, ring)

def moduleFor (file : String) : IO Name := do
  try moduleNameOfFileName file none catch _ => pure `_stdin

-- A fresh module inherits only the imported environment. Derive its private
-- namespace again, just as the upstream frontend does on header load.
-- Passing `targetStx` aligns the cached header syntax with the target file's
-- own header (modulo comments, whitespace, and canonicalized import ordering).
def rebase (prev : InitialSnapshot) (m : Name) (targetStx : Option Syntax := none) : Option InitialSnapshot := do
  let h := truncateToHeader prev
  let parsed ← h.result?
  let proc := parsed.processedSnap.get
  let ready ← proc.result?
  let env := ready.cmdState.env.setMainModule m
  let cmdState := { ready.cmdState with
    env
    auxDeclNGen := { ready.cmdState.auxDeclNGen with namePrefix := mkPrivateName env .anonymous } }
  let fresh := { proc with result? := some { ready with cmdState } }
  return { h with
    stx := targetStx.getD h.stx
    result? := some { parsed with processedSnap := .finished none fresh } }

def options : Options := Elab.async.set {} true

def check (file text : String) (m : Name) (prev : Option InitialSnapshot) (opts : Options := options) :
    IO InitialSnapshot := do
  let ictx := Parser.mkInputContext text file
  let setup stx := pure (.ok {
    mainModuleName := m, imports := stx.imports, isModule := stx.isModule
    opts := opts, trustLevel := 0 })
  unsafe enableInitializersExecution
  Language.Lean.process setup prev { ictx with }

def report (s : Session) (action : String) : IO Unit := do
  let some frame := current s | throw <| IO.userError "empty revision"
  if frame.address != s.cursor.particle || s.cursor.cavity_gen != s.cursor.shell_gen ||
      s.cursor.cavity_gen != s.cursor.light_gen || s.cursor.light_accum != frame.errors then
    throw <| IO.userError "revision invariant failed"
  let response := Json.mkObj [
    ("action", toJson action), ("revision", toJson frame.address.w0.toNat),
    ("parent", toJson frame.parent.w0.toNat), ("accepted", toJson (frame.errors == 0)),
    ("errors", toJson frame.errors), ("messages", .arr frame.messages)]
  IO.println response.compress
  (← IO.getStdout).flush

def submitCached (s : Session) (text : String) (snap : InitialSnapshot) (errors : Nat)
    (messages : Array Json) (wantMsgs : Bool) : IO Session := do
  if s.frames.size >= 4294967295 || text.utf8ByteSize >= 4294967296 then
    throw <| IO.userError "revision address exhausted"
  if messages.size >= 4294967296 then throw <| IO.userError "diagnostic count exhausted"
  let addr : Address := ⟨(s.frames.size + 1).toUInt32, text.utf8ByteSize.toUInt32,
    errors.toUInt32, messages.size.toUInt32⟩
  let parent := s.cursor.particle
  let frame := Frame.mk (some snap) text addr parent errors messages
  let newIdx := s.frames.size
  let memo := insertMemo s text { snap, errors, messages, hasMessages := wantMsgs }
  let s1 : Session := { s with frames := s.frames.push frame, cursor := (move parent addr).fwd s.cursor, memo }
  let (frames', lru', ring') := touchLru s1 newIdx
  return { s1 with frames := frames', lru := lru', snapRing := ring' }

def submit (s : Session) (file text : String) (m : Name) (wantMsgs : Bool := true) : IO Session := do
  if let some hit := lookupMemo s text wantMsgs then
    let msgs := if wantMsgs then hit.messages else #[]
    return ← submitCached s text hit.snap hit.errors msgs hit.hasMessages
  let snap ← check file text m (nearestSnap s text)
  let (errors, messages) ← collectDiagnostics snap wantMsgs
  if (waitForFinalCmdState? snap).isNone && errors == 0 then
    throw <| IO.userError "frontend did not produce a final state"
  submitCached s text snap errors messages wantMsgs

def undo (s : Session) : Except String Session := do
  let some f := current s | throw "empty session"
  if f.parent.w0 == 0 then throw "first revision"
  return { s with cursor := (move f.parent f.address).rev s.cursor }

def redo (s : Session) (n : Nat) : Except String Session := do
  if n == 0 then throw "revision numbers start at one"
  let some f := s.frames[n - 1]? | throw "unknown revision"
  if f.parent != s.cursor.particle then throw "select a direct child"
  return { s with cursor := (move f.parent f.address).fwd s.cursor }

def jumpTo (s : Session) (n : Nat) : Except String Session := do
  if n == 0 then throw "revision numbers start at one"
  let some f := s.frames[n - 1]? | throw "unknown revision"
  return { s with cursor := Glean.jump s.cursor f.address }

-- Input offsets count Unicode scalar values by default (`start`/`stop`), or
-- O(1) UTF-8 byte offsets when `byteStart`/`byteStop` are supplied.
def edit (s : Session) (req : Json) : Except String String := do
  let some frame := current s | throw "send an initial source first"
  let text ← req.getObjValAs? String "text"
  let source := frame.source
  if let .ok bStart := req.getObjValAs? Nat "byteStart" then
    let bStop ← req.getObjValAs? Nat "byteStop"
    if bStart > bStop || bStop > source.utf8ByteSize then throw "edit outside the source"
    let pre := String.Pos.Raw.extract source ⟨0⟩ ⟨bStart⟩
    let post := String.Pos.Raw.extract source ⟨bStop⟩ ⟨source.utf8ByteSize⟩
    return pre ++ text ++ post
  let start ← req.getObjValAs? Nat "start"
  let stop ← req.getObjValAs? Nat "stop"
  if start > stop || stop > source.length then throw "edit outside the source"
  return (source.take start).copy ++ text ++ (source.drop stop).copy

private def reqWantMessages (req : Json) : Bool :=
  match req.getObjValAs? Bool "messages" with
  | .ok b => b
  | .error _ => true

private def probeText (s : Session) (file text : String) (m : Name) (wantMsgs : Bool) : IO Unit := do
  let (errors, messages) ← match lookupMemo s text wantMsgs with
    | some hit => pure (hit.errors, if wantMsgs then hit.messages else #[])
    | none => do
      let snap ← check file text m (nearestSnap s text)
      let (errs, msgs) ← collectDiagnostics snap wantMsgs
      if (waitForFinalCmdState? snap).isNone && errs == 0 then
        throw <| IO.userError "frontend did not produce a final state"
      pure (errs, msgs)
  let response := Json.mkObj [
    ("action", toJson "probe"),
    ("accepted", toJson (errors == 0)),
    ("errors", toJson errors),
    ("messages", .arr messages)]
  IO.println response.compress
  (← IO.getStdout).flush

private partial def splitChunks {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  let step := max 1 k
  let rec go : List α → List (List α)
    | [] => []
    | ys => ys.take step :: go (ys.drop step)
  go xs

private def forkCheck (s : Session) (file : String) (m : Name) (req : Json) : IO Session := do
  let cands ← IO.ofExcept (req.getObjValAs? (Array String) "candidates")
  let wantMsgs := reqWantMessages req
  let commitMode := match req.getObjValAs? String "commit" with
    | .ok mode => mode
    | .error _ => "none"
  let jobs := match req.getObjValAs? Nat "jobs" with
    | .ok j => max 1 j
    | .error _ => 4
  -- Disable inner async tactic fan-out when fanning out >= 4 concurrent branches.
  let branchOpts : Options := if cands.size >= 4 then Elab.async.set {} false else options
  -- Work-stealing atomic-index pool so one slow candidate never stalls the remaining cores.
  let nextIdx ← IO.mkRef (0 : Nat)
  let outRef ← IO.mkRef (Array.replicate cands.size
    (none : Option (Nat × String × Option InitialSnapshot × Nat × Array Json)))
  let workerCount := min jobs cands.size
  let mut workers : Array (Task (Except IO.Error Unit)) := #[]
  for _ in [:workerCount] do
    let t ← IO.asTask do
      repeat
        let idx ← nextIdx.modifyGet fun i => (i, i + 1)
        if idx >= cands.size then break
        let txt := cands[idx]!
        let row ← match lookupMemo s txt wantMsgs with
          | some hit => pure (idx, txt, some hit.snap, hit.errors, if wantMsgs then hit.messages else #[])
          | none =>
            let base := nearestSnap s txt
            let snap ← check file txt m base branchOpts
            let (errs, msgs) ← collectDiagnostics snap wantMsgs
            pure (idx, txt, some snap, errs, msgs)
        outRef.modify fun arr => arr.set! idx (some row)
    workers := workers.push t
  for t in workers do
    IO.ofExcept t.get
  let results := (← outRef.get).filterMap id
  let mut nextSession := s
  let mut committedRev : Option Nat := none
  if commitMode == "first_accepted" then
    for (_, txt, snap?, errs, msgs) in results do
      if committedRev.isNone && errs == 0 then
        if let some sn := snap? then
          nextSession ← submitCached nextSession txt sn errs msgs wantMsgs
          committedRev := some nextSession.frames.size
  let jsonRows := results.map fun (idx, _, _, errs, msgs) =>
    Json.mkObj [
      ("index", toJson idx),
      ("accepted", toJson (errs == 0)),
      ("errors", toJson errs),
      ("messages", .arr msgs)]
  let baseFields : List (String × Json) := [
    ("action", toJson "fork_check"),
    ("results", .arr jsonRows)]
  let fields := match committedRev with
    | some r => baseFields ++ [("committed_revision", toJson r)]
    | none => baseFields
  IO.println (Json.mkObj fields).compress
  (← IO.getStdout).flush
  return nextSession

def session (file : String) (maxSnaps : Option Nat := none) : IO UInt32 := do
  let m ← moduleFor file
  let stdin ← IO.getStdin
  let mut s : Session := { maxSnapshots := maxSnaps }
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    try
      let req ← IO.ofExcept (Json.parse line)
      let op ← IO.ofExcept (req.getObjValAs? String "op")
      let wantMsgs := reqWantMessages req
      match op with
      | "probe" =>
        let text ← IO.ofExcept (req.getObjValAs? String "text")
        probeText s file text m wantMsgs
      | "probe_edit" =>
        let text ← IO.ofExcept (edit s req)
        probeText s file text m wantMsgs
      | "fork_check" =>
        s ← forkCheck s file m req
      | _ =>
        let next ← match op with
          | "read" => do submit s file (← IO.FS.readFile file) m wantMsgs
          | "check" => do
            let text ← IO.ofExcept (req.getObjValAs? String "text")
            submit s file text m wantMsgs
          | "edit" => do
            let text ← IO.ofExcept (edit s req)
            submit s file text m wantMsgs
          | "undo" => IO.ofExcept (undo s)
          | "redo" => do
            let n ← IO.ofExcept (req.getObjValAs? Nat "revision")
            IO.ofExcept (redo s n)
          | "jump" => do
            let n ← IO.ofExcept (req.getObjValAs? Nat "revision")
            IO.ofExcept (jumpTo s n)
          | _ => throw (IO.userError "expected check, read, edit, undo, redo, jump, probe, probe_edit or fork_check")
        report next op
        s := next
    catch e =>
      IO.println (Json.mkObj [("error", toJson e.toString)]).compress
      (← IO.getStdout).flush
  return 0

-- Preserve Lean's command locations and code quality records when serializing.
private partial def lints (s : SnapshotTree) (atCmd : Option Syntax)
    (acc : Array (Option Syntax × MessageLog)) : Array (Option Syntax × MessageLog) :=
  s.children.foldl (init := acc.push (atCmd, s.element.diagnostics.msgLog))
    fun xs t => lints t.get (t.stx? <|> atCmd) xs

private def emit (snap : InitialSnapshot) (file : System.FilePath) : IO Unit := do
  let some state := waitForFinalCmdState? snap
    | throw <| IO.userError "missing final command state"
  let mut env := state.env
  for t in state.codeQualityEntryTasks do
    env := Lean.Linter.codeQualityLogExt.modifyState env fun xs => xs ++ t.get
  let finalEnv ← Lean.Linter.recordLints snap.ictx.fileMap env (lints (toSnapshotTree snap) none #[])
  let opts := state.scopes[0]!.opts
  writeModule (writeIR := !Compiler.compiler.postponeCompile.get opts) finalEnv file

@[extern "glean_setenv"]
opaque setEnvVar (key val : @& String) : IO Unit

private structure Input where
  file : String
  name : Name
  source : String
  key : String
  importKey : ImportKey
  headerStx : Syntax
  imports : Array Import
  valid : Bool
deriving Inhabited

private def entryLt (a b : ImportEntry) : Bool :=
  if a.module != b.module then a.module < b.module
  else if a.importAll != b.importAll then !a.importAll && b.importAll
  else if a.isExported != b.isExported then !a.isExported && b.isExported
  else !a.isMeta && b.isMeta

private def dedupSorted : List ImportEntry → List ImportEntry
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

private def canonicalImportKey (isModule : Bool) (imps : Array Import) : ImportKey :=
  let entries := imps.toList.map fun i =>
    { module := i.module.toString, importAll := i.importAll, isExported := i.isExported, isMeta := i.isMeta }
  let sorted := entries.mergeSort (fun a b => entryLt a b || a == b)
  (isModule, dedupSorted sorted)

private def readInput (file : String) (compile : Bool) : IO Input := do
  let name ← if compile then moduleNameOfFileName file none else moduleFor file
  let source ← IO.FS.readFile file
  let ctx := Parser.mkInputContext source file
  let (stx, pos, log) ← Parser.parseHeader ctx
  let key := String.Pos.Raw.extract ctx.inputString 0 (stx.raw.getTailPos?.getD pos.pos)
  let imps := Elab.HeaderSyntax.imports stx
  let importKey := canonicalImportKey (Elab.HeaderSyntax.isModule stx) imps
  return { file, name, source, key, importKey, headerStx := stx.raw, imports := imps, valid := !log.hasErrors }

-- Extensions register in the process. A saved environment from a different
-- import set may have fewer extension slots than the current registry.
-- Matching canonicalized `ImportKey` shares one post-import environment across
-- files that differ only in header comments, whitespace, or import order.
private def sameHeader (a b : Input) : Bool := a.valid && b.valid && a.importKey == b.importKey

private def parseBatchFlags (args : List String) : IO (Nat × Options × Array String × List String) := do
  let mut jobs : Nat := 4
  let mut opts : Options := options
  let mut fwd : Array String := #[]
  let mut files : List String := []
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "-j" :: nStr :: tail =>
      match nStr.toNat? with
      | some n => jobs := max 1 n; fwd := fwd.push s!"-j{max 1 n}"; rest := tail
      | none => throw <| IO.userError s!"invalid -j value: {nStr}"
    | flag :: tail =>
      if let some nStr := flag.dropPrefix? "-j" then
        if !nStr.isEmpty then
          match nStr.toNat? with
          | some n => jobs := max 1 n; fwd := fwd.push flag; rest := tail
          | none => throw <| IO.userError s!"invalid -j value: {nStr}"
        else
          files := files ++ [flag]; rest := tail
      else if let some dOpt := flag.dropPrefix? "-D" then
        if !dOpt.isEmpty then
          opts ← Glean.Editor.setConfigOption opts dOpt.copy
          fwd := fwd.push flag
          rest := tail
        else
          files := files ++ [flag]; rest := tail
      else
        files := files ++ [flag]; rest := tail
    | [] => break
  return (jobs, opts, fwd, files)

private def runGroup (out : Option System.FilePath) (files : List Input)
    (jobs : Nat := 4) (baseOpts : Options := options) : IO UInt32 := do
  let mut slots : List (ImportKey × InitialSnapshot) := []
  let mut failed := false
  let opts := if out.isSome then Lean.internal.cmdlineSnapshots.set baseOpts true else baseOpts
  let checkAndEmit (f : Input) (prev : Option InitialSnapshot) (emitAsync : Bool) :
      IO (InitialSnapshot × Bool) := do
    let snap ← check f.file f.source f.name prev opts
    let _ := waitForFinalCmdState? snap
    let nodes := (toSnapshotTree snap).getAll
    let hasErr := nodes.any (fun n => n.diagnostics.msgLog.hasErrors)
    if emitAsync then
      if let some dir := out then
        if !hasErr && (waitForFinalCmdState? snap).isSome then
          let path := modToFilePath dir f.name "olean"
          if let some parent := path.parent then IO.FS.createDirAll parent
          if ← path.pathExists then throw <| IO.userError s!"duplicate output {path}"
          emit snap path
    return (snap, hasErr)
  match files with
  | [] => return 0
  | first :: rest =>
    -- Always process the first file to warm and validate the shared post-import header snapshot.
    let (snap0, _) ← checkAndEmit first none false
    let err0 ← (toSnapshotTree snap0).runAndReport opts
    if err0 || (waitForFinalCmdState? snap0).isNone then
      failed := true
    else if let some dir := out then
      let path := modToFilePath dir first.name "olean"
      if let some parent := path.parent then IO.FS.createDirAll parent
      if ← path.pathExists then throw <| IO.userError s!"duplicate output {path}"
      emit snap0 path
    let h0 := truncateToHeader snap0
    if h0.processedResult.get.isSome &&
        (toSnapshotTree h0).getAll.all (fun n => n.diagnostics.msgLog.toArray.isEmpty) then
      slots := [(first.importKey, h0)]
    if rest.isEmpty then
      return if failed then 1 else 0
    -- If header warm-up succeeded and we have multiple independent files, elaborate in bounded parallel waves.
    if !slots.isEmpty && jobs > 1 && rest.length >= 2 then
      let chunks := splitChunks jobs rest
      for chunk in chunks do
        -- Ensure parent dirs exist before parallel emit tasks write distinct .olean paths.
        if let some dir := out then
          for f in chunk do
            let path := modToFilePath dir f.name "olean"
            if let some parent := path.parent then IO.FS.createDirAll parent
        let tasks ← chunk.mapM fun f => do
          let prev := (selectImportHeader f.importKey slots).bind fun item =>
            rebase item.2 f.name (some f.headerStx)
          IO.asTask (checkAndEmit f prev out.isSome)
        for (f, t) in chunk.zip tasks do
          let (snap, _) ← IO.ofExcept t.get
          let errors ← (toSnapshotTree snap).runAndReport opts
          if errors || (waitForFinalCmdState? snap).isNone then
            failed := true
          else if out.isSome then
            -- Already emitted inside task when `!hasErr`; verify path exists if needed.
            let path := modToFilePath out.get! f.name "olean"
            if !(← path.pathExists) then emit snap path
    else
      for f in rest do
        let prev := (selectImportHeader f.importKey slots).bind fun item =>
          rebase item.2 f.name (some f.headerStx)
        let snap ← check f.file f.source f.name prev opts
        let errors ← (toSnapshotTree snap).runAndReport opts
        if errors || (waitForFinalCmdState? snap).isNone then
          failed := true
        else if let some dir := out then
          let path := modToFilePath dir f.name "olean"
          if let some parent := path.parent then IO.FS.createDirAll parent
          if ← path.pathExists then throw <| IO.userError s!"duplicate output {path}"
          emit snap path
        let h := truncateToHeader snap
        if h.processedResult.get.isSome &&
            (toSnapshotTree h).getAll.all (fun n => n.diagnostics.msgLog.toArray.isEmpty) then
          slots := [(f.importKey, h)]
        else
          slots := []
    return if failed then 1 else 0

private partial def collectObjects (src dst : System.FilePath) : IO Unit := do
  for entry in ← src.readDir do
    let target := dst / entry.fileName
    if ← entry.path.isDir then
      IO.FS.createDirAll target
      collectObjects entry.path target
    else
      if ← target.pathExists then throw <| IO.userError s!"duplicate output {target}"
      IO.FS.rename entry.path target
  IO.FS.removeDir src

private partial def partitionGroups (compile : Bool) (plan : List Input) : List (List Input) :=
  let rec go : List Input → List (List Input)
    | [] => []
    | first :: rest =>
      let (matching, others) := if compile then rest.partition (sameHeader first)
                               else rest.span (sameHeader first)
      (first :: matching) :: go others
  go plan

/-- Check in input order. Compilation can group nonadjacent independent modules.
    Start isolated workers for distinct canonical import sets (in parallel up to `jobs`)
    and merge objects only after successful serialization. -/
def batch (files : List String) (out : Option System.FilePath := none)
    (jobs : Nat := 4) (baseOpts : Options := options) (fwdFlags : Array String := #[])
    (allowExistingOut : Bool := false) : IO UInt32 := do
  if files.isEmpty then throw <| IO.userError "supply at least one Lean file"
  let plan ← files.mapM (readInput · out.isSome)
  if let some dir := out then
    let mut names : NameSet := {}
    for f in plan do
      if !f.file.endsWith ".lean" then throw <| IO.userError s!"expected a .lean file: {f.file}"
      if names.contains f.name then throw <| IO.userError s!"duplicate module {f.name}"
      names := names.insert f.name
    for f in plan do
      if f.imports.any (fun i => names.contains i.module) then
        throw <| IO.userError s!"{f.file} imports another batch input. build dependencies first"
    if allowExistingOut then IO.FS.createDirAll dir else IO.FS.createDir dir
  let groups := partitionGroups out.isSome plan
  match groups with
  | [] => return 0
  | [only] => return ← runGroup out only jobs baseOpts
  | _ =>
    let app := (← IO.appPath).toString
    let mut status : UInt32 := 0
    let indexed := (List.range groups.length).zip groups
    let groupJobs := max 1 (min jobs groups.length)
    let innerJobs := max 1 (jobs / groupJobs)
    let childFlags := fwdFlags.filter (fun s => !s.startsWith "-j") |>.push s!"-j{innerJobs}"
    for chunk in splitChunks groupJobs indexed do
      let mut procs : List (Option System.FilePath × IO.Process.Child ⟨.null, .piped, .inherit⟩) := []
      for (idx, group) in chunk do
        let sub := out.map (· / s!".glean-{idx}")
        let args := match sub with
          | some d => #["--compile-batch", d.toString] ++ childFlags
          | none => #["--batch"] ++ childFlags
        let child ← IO.Process.spawn {
          cmd := app
          args := args ++ (group.map (·.file)).toArray
          stdin := .null
          stdout := .piped
          stderr := .inherit
        }
        procs := procs ++ [(sub, child)]
      for (sub, child) in procs do
        let outText ← child.stdout.readToEnd
        if !outText.isEmpty then
          (← IO.getStdout).putStr outText
          (← IO.getStdout).flush
        let rc ← child.wait
        if rc != 0 then status := rc
        else if let some dir := out then
          if let some d := sub then collectObjects d dir
    return status

/-- Compile a dependency DAG of modules using a continuous ready-queue scheduler
    (`IO.waitAny`) that launches newly-ready modules the instant their dependencies finish
    (never blocking on slow siblings), while still grouping independent leaf fan-outs
    with matching canonical import sets to share one post-import header snapshot. -/
def compileDag (outDir : System.FilePath) (jobs : Nat) (baseOpts : Options)
    (fwdFlags : Array String) (files : List String) : IO UInt32 := do
  if files.isEmpty then throw <| IO.userError "supply at least one Lean file"
  let plan ← files.mapM (readInput · true)
  let planArr := plan.toArray
  let n := planArr.size
  let mut nameToIdx : Std.HashMap Name Nat := {}
  for i in [:n] do
    let f := planArr[i]!
    if !f.file.endsWith ".lean" then throw <| IO.userError s!"expected a .lean file: {f.file}"
    if nameToIdx.contains f.name then throw <| IO.userError s!"duplicate module {f.name}"
    nameToIdx := nameToIdx.insert f.name i
  let mut inDeg : Array Nat := Array.replicate n 0
  let mut dependents : Array (Array Nat) := Array.replicate n #[]
  for i in [:n] do
    let f := planArr[i]!
    let mut seenDeps : Std.HashMap Nat Unit := {}
    for imp in f.imports do
      if let some depIdx := nameToIdx[imp.module]? then
        if !seenDeps.contains depIdx then
          seenDeps := seenDeps.insert depIdx ()
          inDeg := inDeg.set! i (inDeg[i]! + 1)
          dependents := dependents.set! depIdx (dependents[depIdx]!.push i)
  -- Fail-closed Kahn cycle pre-check before spawning any worker.
  let mut kDeg := inDeg
  let mut kQueue : Array Nat := #[]
  for i in [:n] do
    if kDeg[i]! == 0 then kQueue := kQueue.push i
  let mut kHead : Nat := 0
  while kHead < kQueue.size do
    let u := kQueue[kHead]!
    kHead := kHead + 1
    for v in dependents[u]! do
      let d := kDeg[v]! - 1
      kDeg := kDeg.set! v d
      if d == 0 then kQueue := kQueue.push v
  if kQueue.size < n then
    let mut stuck : List String := []
    for i in [:n] do
      if kDeg[i]! > 0 then stuck := stuck ++ [planArr[i]!.name.toString]
    throw <| IO.userError s!"cyclic or unresolved module dependencies: {", ".intercalate stuck}"
  IO.FS.createDirAll outDir
  let curPath := (← IO.getEnv "LEAN_PATH").getD ""
  let sep := if System.Platform.isWindows then ";" else ":"
  let newPath := if curPath.isEmpty then outDir.toString else s!"{outDir.toString}{sep}{curPath}"
  setEnvVar "LEAN_PATH" newPath
  initSearchPath (← getBuildDir)
  let app := (← IO.appPath).toString
  let maxWorkers := max 1 jobs
  let mut ready : Array Nat := #[]
  for i in [:n] do
    if inDeg[i]! == 0 then ready := ready.push i
  let mut active : List (Nat × Array Nat × System.FilePath × Task (Except IO.Error (Nat × UInt32 × String))) := []
  let mut builtCount : Nat := 0
  let mut nextJobId : Nat := 0
  let mut failedRc : UInt32 := 0
  let baseFlags := fwdFlags.filter (fun s => !s.startsWith "-j")
  while builtCount < n && failedRc == 0 do
    while active.length < maxWorkers && !ready.isEmpty do
      -- Prioritize internal DAG nodes (with downstream dependents) so dependent chains start immediately.
      let mut pickPos : Nat := 0
      for pos in [:ready.size] do
        if !dependents[ready[pos]!]!.isEmpty then
          pickPos := pos
          break
      let firstIdx := ready[pickPos]!
      ready := ready.eraseIdx! pickPos
      let mut unitIdxs : Array Nat := #[firstIdx]
      -- Group independent leaf modules sharing the same canonical import key into one header-sharing batch.
      if dependents[firstIdx]!.isEmpty then
        let firstInp := planArr[firstIdx]!
        let mut keepReady : Array Nat := #[]
        for rIdx in ready do
          if dependents[rIdx]!.isEmpty && sameHeader firstInp planArr[rIdx]! then
            unitIdxs := unitIdxs.push rIdx
          else
            keepReady := keepReady.push rIdx
        ready := keepReady
      let jid := nextJobId
      nextJobId := nextJobId + 1
      let subDir := outDir / s!".glean-dag-{jid}"
      let unitFiles := unitIdxs.map fun idx => planArr[idx]!.file
      let innerJobs := if unitIdxs.size > 1 then max 1 (maxWorkers - active.length) else 1
      let childArgs := #["--compile-batch", subDir.toString] ++ baseFlags.push s!"-j{innerJobs}" ++ unitFiles
      let t ← IO.asTask do
        let child ← IO.Process.spawn {
          cmd := app
          args := childArgs
          stdin := .null
          stdout := .piped
          stderr := .inherit
        }
        let outText ← child.stdout.readToEnd
        let rc ← child.wait
        pure (jid, rc, outText)
      active := active ++ [(jid, unitIdxs, subDir, t)]
    match active with
    | [] =>
      let mut stuck : List String := []
      for i in [:n] do
        if inDeg[i]! > 0 then stuck := stuck ++ [planArr[i]!.name.toString]
      throw <| IO.userError s!"cyclic or unresolved module dependencies: {", ".intercalate stuck}"
    | firstAct :: restAct =>
      let tasks := (firstAct :: restAct).map (·.2.2.2)
      let doneRes ← IO.waitAny tasks (by simp [tasks])
      let (doneId, rc, outText) ← IO.ofExcept doneRes
      let (doneList, stillActive) := active.partition fun entry => entry.1 == doneId
      active := stillActive
      if !outText.isEmpty then
        (← IO.getStdout).putStr outText
        (← IO.getStdout).flush
      if rc != 0 then
        failedRc := rc
      else
        for (_, unitIdxs, subDir, _) in doneList do
          collectObjects subDir outDir
          builtCount := builtCount + unitIdxs.size
          for u in unitIdxs do
            for v in dependents[u]! do
              let d := inDeg[v]! - 1
              inDeg := inDeg.set! v d
              if d == 0 then ready := ready.push v
  if failedRc != 0 then
    for (_, _, _, t) in active do
      let _ ← IO.ofExcept t.get
    return failedRc
  let _ := baseOpts
  return 0

private unsafe def runLawMain (env : Environment) (opts : Options) : IO Unit := do
  match env.evalConst (IO Unit) opts `main (checkMeta := false) with
  | .ok act => act
  | .error e => throw <| IO.userError s!"failed to run law main: {e}"

private structure LawBatchConfig where
  jobs : Nat := 4
  withSeal : Bool := false
  optMode : Bool := false
  emitCuda : Bool := false
  cudaOcc : Bool := false
  opts : Options := options.setBool `warningAsError true
  files : List String := []

private def parseLawBatchFlags (args : List String) : IO LawBatchConfig := do
  let mut cfg : LawBatchConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "-j" :: nStr :: tail =>
      match nStr.toNat? with
      | some n => cfg := { cfg with jobs := max 1 n }; rest := tail
      | none => throw <| IO.userError s!"invalid -j value: {nStr}"
    | "--seal" :: tail => cfg := { cfg with withSeal := true }; rest := tail
    | "--opt" :: tail => cfg := { cfg with optMode := true }; rest := tail
    | "--law-cuda" :: tail => cfg := { cfg with emitCuda := true }; rest := tail
    | "--cuda-occ" :: tail => cfg := { cfg with cudaOcc := true }; rest := tail
    | flag :: tail =>
      if let some nStr := flag.dropPrefix? "-j" then
        if !nStr.isEmpty then
          match nStr.toNat? with
          | some n => cfg := { cfg with jobs := max 1 n }; rest := tail
          | none => throw <| IO.userError s!"invalid -j value: {nStr}"
        else
          cfg := { cfg with files := cfg.files ++ [flag] }; rest := tail
      else if let some dOpt := flag.dropPrefix? "-D" then
        if !dOpt.isEmpty then
          let o ← Glean.Editor.setConfigOption cfg.opts dOpt.copy
          cfg := { cfg with opts := o }; rest := tail
        else
          cfg := { cfg with files := cfg.files ++ [flag] }; rest := tail
      else
        cfg := { cfg with files := cfg.files ++ [flag] }; rest := tail
    | [] => break
  return cfg

/-- Check and emit C (and optionally CUDA & JSON seals) for a batch of `.lean` law files
    while loading `import glean.speak` only once on the first file, elaborating all remaining
    files in a work-stealing `IO.asTask` pool, and serializing only the final `< 1 ms` file
    writes on the main thread so process-global `setenv` never races across workers. -/
def lawBatch (outDir : System.FilePath) (cfg : LawBatchConfig) : IO UInt32 := do
  if cfg.files.isEmpty then throw <| IO.userError "supply at least one law file"
  IO.FS.createDirAll outDir
  let plan ← cfg.files.mapM (readInput · false)
  let opts := cfg.opts
  let prevOpt := (← IO.getEnv "GLEAN_OPT").getD ""
  let prevCuda := (← IO.getEnv "GLEAN_CUDA").getD ""
  let prevOcc := (← IO.getEnv "GLEAN_CUDA_OCC").getD ""
  if cfg.optMode then setEnvVar "GLEAN_OPT" "1"
  if cfg.emitCuda then setEnvVar "GLEAN_CUDA" "1"
  if cfg.cudaOcc then setEnvVar "GLEAN_CUDA_OCC" "1"
  try
    let emitOne (f : Input) (snap : InitialSnapshot) : IO Bool := do
      let errors ← (toSnapshotTree snap).runAndReport opts
      let some finalState := waitForFinalCmdState? snap
        | return true
      if errors then
        return true
      let stem := (System.FilePath.mk f.file).fileStem.getD "law"
      let outPath := (outDir / (stem ++ ".inc")).toString
      let sealPath := if cfg.withSeal then (outDir / (stem ++ ".seal")).toString else ""
      setEnvVar "GLEAN_OUT" outPath
      setEnvVar "GLEAN_SEAL_OUT" sealPath
      try
        unsafe runLawMain finalState.env opts
      finally
        setEnvVar "GLEAN_OUT" ""
        setEnvVar "GLEAN_SEAL_OUT" ""
      return false
    match plan with
    | [] => return 0
    | first :: rest =>
      let mut failed := false
      let planArr := plan.toArray
      if cfg.jobs > 1 && planArr.size >= 2 && first.valid then
        -- Warm the shared post-import header snapshot ONCE using only the header slice (~200 ms),
        -- then elaborate ALL N law files (including the first!) in parallel via work-stealing tasks.
        let hdrSnap ← check first.file first.key first.name none opts
        let h0 := truncateToHeader hdrSnap
        let mut slots : List (ImportKey × InitialSnapshot) := []
        if h0.processedResult.get.isSome &&
            (toSnapshotTree h0).getAll.all (fun n => n.diagnostics.msgLog.toArray.isEmpty) then
          slots := [(first.importKey, h0)]
        let nextIdx ← IO.mkRef (0 : Nat)
        let snapsRef ← IO.mkRef (Array.replicate planArr.size (none : Option InitialSnapshot))
        let workerCount := min cfg.jobs planArr.size
        let workerOpts := if workerCount >= 2 then Elab.async.set opts false else opts
        let mut workers : Array (Task (Except IO.Error Unit)) := #[]
        for _ in [:workerCount] do
          let t ← IO.asTask do
            repeat
              let idx ← nextIdx.modifyGet fun i => (i, i + 1)
              if idx >= planArr.size then break
              let f := planArr[idx]!
              let prev := (selectImportHeader f.importKey slots).bind fun item =>
                rebase item.2 f.name (some f.headerStx)
              let snap ← check f.file f.source f.name prev workerOpts
              let _ := waitForFinalCmdState? snap
              let _ := (toSnapshotTree snap).getAll
              snapsRef.modify fun arr => arr.set! idx (some snap)
          workers := workers.push t
        for t in workers do
          IO.ofExcept t.get
        let snaps ← snapsRef.get
        for i in [:planArr.size] do
          match snaps[i]! with
          | some snap => if ← emitOne planArr[i]! snap then failed := true
          | none => failed := true
      else
        let mut slots : List (ImportKey × InitialSnapshot) := []
        for f in first :: rest do
          let prev := (selectImportHeader f.importKey slots).bind fun item =>
            rebase item.2 f.name (some f.headerStx)
          let snap ← check f.file f.source f.name prev opts
          if ← emitOne f snap then failed := true
          let h := truncateToHeader snap
          if h.processedResult.get.isSome &&
              (toSnapshotTree h).getAll.all (fun n => n.diagnostics.msgLog.toArray.isEmpty) then
            slots := [(f.importKey, h)]
      return if failed then 1 else 0
  finally
    setEnvVar "GLEAN_OPT" prevOpt
    setEnvVar "GLEAN_CUDA" prevCuda
    setEnvVar "GLEAN_CUDA_OCC" prevOcc

end Glean

def main (args : List String) : IO UInt32 := do
  initSearchPath (← getBuildDir)
  match args with
  | "--worker" :: rest => Glean.Editor.run rest
  | ["--session", "--max-snapshots", kStr, file] => do
      match kStr.toNat? with
      | some k => Glean.session file (some k)
      | none => throw <| IO.userError s!"invalid --max-snapshots value: {kStr}"
  | ["--session", file] => Glean.session file
  | "--compile-batch" :: out :: rest => do
      let (jobs, opts, fwd, files) ← Glean.parseBatchFlags rest
      Glean.batch files (some out) jobs opts fwd
  | "--compile-dag" :: out :: rest => do
      let (jobs, opts, fwd, files) ← Glean.parseBatchFlags rest
      Glean.compileDag out jobs opts fwd files
  | "--law-batch" :: out :: rest => do
      let cfg ← Glean.parseLawBatchFlags rest
      Glean.lawBatch out cfg
  | "--batch" :: rest => do
      let (jobs, opts, fwd, files) ← Glean.parseBatchFlags rest
      Glean.batch files none jobs opts fwd
  | _ => IO.eprintln "usage: glean --session file.lean | --batch file.lean ... | --compile-batch new_dir file.lean ... | --compile-dag dir file.lean ... | --law-batch dir [-j N] [--opt] [--law-cuda] [--cuda-occ] [--seal] file.lean ..."; return 2
