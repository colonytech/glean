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

def check (file text : String) (m : Name) (prev : Option InitialSnapshot) :
    IO InitialSnapshot := do
  let ictx := Parser.mkInputContext text file
  let setup stx := pure (.ok {
    mainModuleName := m, imports := stx.imports, isModule := stx.isModule
    opts := options, trustLevel := 0 })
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

def batch (files : List String) : IO UInt32 := do
  if files.isEmpty then throw <| IO.userError "supply at least one Lean file"
  let mut header : Option InitialSnapshot := none
  let mut failed := false
  for file in files do
    let m ← moduleFor file
    let snap ← check file (← IO.FS.readFile file) m (header.bind (rebase · m))
    let hasErrors ← (toSnapshotTree snap).runAndReport options
    if hasErrors || (waitForFinalCmdState? snap).isNone then failed := true
    header := if snap.processedResult.get.isSome then some (truncateToHeader snap) else none
  return if failed then 1 else 0

end Glean

def main (args : List String) : IO UInt32 := do
  initSearchPath (← getBuildDir)
  match args with
  | "--worker" :: rest => Glean.Editor.run rest
  | ["--session", file] => Glean.session file
  | "--batch" :: files => Glean.batch files
  | _ => IO.eprintln "usage: glean --session file.lean | --batch file.lean ..."; return 2
