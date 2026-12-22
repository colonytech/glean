import Lean.Elab.Frontend
import model
import worker

open Lean Lean.Language Lean.Language.Lean
open leanonme.jolt_spec leanonme.cavity_core
namespace Glean

structure Frame where
  snap : InitialSnapshot
  address : Address
  parent : Address
  errors : Nat
  messages : Array Json

structure Session where
  frames : Array Frame := #[]
  cursor : Cursor := origin

def current (s : Session) : Option Frame :=
  s.frames[s.cursor.particle.w0.toNat - 1]?.filter fun _ => s.cursor.particle.w0 != 0

def moduleFor (file : String) : IO Name := do
  try moduleNameOfFileName file none catch _ => pure `_stdin

-- A fresh module inherits only the imported environment. Derive its private
-- namespace again, just as the upstream frontend does on header load.
def rebase (prev : InitialSnapshot) (m : Name) : Option InitialSnapshot := do
  let h := truncateToHeader prev
  let parsed ← h.result?
  let proc := parsed.processedSnap.get
  let ready ← proc.result?
  let env := ready.cmdState.env.setMainModule m
  let cmdState := { ready.cmdState with
    env
    auxDeclNGen := { ready.cmdState.auxDeclNGen with namePrefix := mkPrivateName env .anonymous } }
  let fresh := { proc with result? := some { ready with cmdState } }
  return { h with result? := some { parsed with processedSnap := .finished none fresh } }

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

def submit (s : Session) (file text : String) (m : Name) : IO Session := do
  if s.frames.size >= 4294967295 || text.utf8ByteSize >= 4294967296 then
    throw <| IO.userError "revision address exhausted"
  let snap ← check file text m ((current s).map (·.snap))
  let mut messages := #[]
  let mut errors := 0
  for node in (toSnapshotTree snap).getAll do
    for msg in node.diagnostics.msgLog.toArray do
      if msg.severity == .error then errors := errors + 1
      messages := messages.push (← msg.toJson)
  if (waitForFinalCmdState? snap).isNone && errors == 0 then
    throw <| IO.userError "frontend did not produce a final state"
  if messages.size >= 4294967296 then throw <| IO.userError "diagnostic count exhausted"
  let addr : Address := ⟨(s.frames.size + 1).toUInt32, text.utf8ByteSize.toUInt32,
    errors.toUInt32, messages.size.toUInt32⟩
  let parent := s.cursor.particle
  let frame := Frame.mk snap addr parent errors messages
  return ⟨s.frames.push frame, (move parent addr).fwd s.cursor⟩

def undo (s : Session) : Except String Session := do
  let some f := current s | throw "empty session"
  if f.parent.w0 == 0 then throw "first revision"
  return { s with cursor := (move f.parent f.address).rev s.cursor }

def redo (s : Session) (n : Nat) : Except String Session := do
  if n == 0 then throw "revision numbers start at one"
  let some f := s.frames[n - 1]? | throw "unknown revision"
  if f.parent != s.cursor.particle then throw "select a direct child"
  return { s with cursor := (move f.parent f.address).fwd s.cursor }

-- Input offsets count Unicode scalar values. Retain the previous frame so
-- branches can be visited again, even when the new proof has errors.
def edit (s : Session) (req : Json) : Except String String := do
  let some frame := current s | throw "send an initial source first"
  let start ← req.getObjValAs? Nat "start"
  let stop ← req.getObjValAs? Nat "stop"
  let text ← req.getObjValAs? String "text"
  let source := frame.snap.ictx.fileMap.source
  if start > stop || stop > source.length then throw "edit outside the source"
  return (source.take start).copy ++ text ++ (source.drop stop).copy

def session (file : String) : IO UInt32 := do
  let m ← moduleFor file
  let stdin ← IO.getStdin
  let mut s : Session := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    try
      let req ← IO.ofExcept (Json.parse line)
      let op ← IO.ofExcept (req.getObjValAs? String "op")
      let next ← match op with
        | "read" => do submit s file (← IO.FS.readFile file) m
        | "check" => do
          let text ← IO.ofExcept (req.getObjValAs? String "text")
          submit s file text m
        | "edit" => do
          let text ← IO.ofExcept (edit s req)
          submit s file text m
        | "undo" => IO.ofExcept (undo s)
        | "redo" => do
          let n ← IO.ofExcept (req.getObjValAs? Nat "revision")
          IO.ofExcept (redo s n)
        | _ => throw (IO.userError "expected check, read, edit, undo or redo")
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

private structure Input where
  file : String
  name : Name
  source : String
  key : String
  imports : Array Import
  valid : Bool

private def readInput (file : String) (compile : Bool) : IO Input := do
  let name ← if compile then moduleNameOfFileName file none else moduleFor file
  let source ← IO.FS.readFile file
  let ctx := Parser.mkInputContext source file
  let (stx, pos, log) ← Parser.parseHeader ctx
  let key := String.Pos.Raw.extract ctx.inputString 0 (stx.raw.getTailPos?.getD pos.pos)
  return { file, name, source, key, imports := Elab.HeaderSyntax.imports stx, valid := !log.hasErrors }

-- Extensions register in the process. A saved environment from a different
-- import set may have fewer extension slots than the current registry.
private def sameHeader (a b : Input) : Bool := a.valid && b.valid && a.key == b.key

private def runGroup (out : Option System.FilePath) (files : List Input) : IO UInt32 := do
  let mut slots : List (String × InitialSnapshot) := []
  let mut failed := false
  let opts := if out.isSome then Lean.internal.cmdlineSnapshots.set options true else options
  for f in files do
    let prev := (selectHeader f.key slots).bind fun item => rebase item.2 f.name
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
      slots := [(f.key, h)]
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

/-- Check in input order. Compilation can group nonadjacent independent modules.
    Start a fresh worker for each different header and merge its objects only
    after successful serialization. The destination must be a new directory. -/
def batch (files : List String) (out : Option System.FilePath := none) : IO UInt32 := do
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
    IO.FS.createDir dir
  let mut pending := plan
  let mut status := 0
  let mut index := 0
  repeat
    let first :: rest := pending | break
    let (matching, others) := if out.isSome then rest.partition (sameHeader first)
                             else rest.span (sameHeader first)
    let group := first :: matching
    if index == 0 && others.isEmpty then return ← runGroup out group
    let sub := out.map (· / s!".glean-{index}")
    let args := match sub with
      | some d => #["--compile-batch", d.toString]
      | none => #["--batch"]
    let child ← IO.Process.spawn { cmd := (← IO.appPath).toString
                                   args := args ++ (group.map (·.file)).toArray }
    let rc ← child.wait
    if rc != 0 then status := rc
    else if let some dir := out then
      if let some d := sub then collectObjects d dir
    pending := others
    index := index + 1
  return status

end Glean

def main (args : List String) : IO UInt32 := do
  initSearchPath (← getBuildDir)
  match args with
  | "--worker" :: rest => Glean.Editor.run rest
  | ["--session", file] => Glean.session file
  | "--compile-batch" :: out :: files => Glean.batch files (some out)
  | "--batch" :: files => Glean.batch files
  | _ => IO.eprintln "usage: glean --session file.lean | --batch file.lean ... | --compile-batch new_dir file.lean ..."; return 2
