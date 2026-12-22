import Lean.Language.Lean
import model

open Lean Lean.Language Lean.Language.Lean
namespace Glean.Editor

/-- The active header and its command tree share the worker's import epoch. -/
structure Slot where
  snap : InitialSnapshot
  addr : Address

structure History where
  slots : Array Slot := #[]
  cursor : Cursor := origin
  next : Nat := 0

def capacity : Nat := 8

/-- Only the reporter admits a snapshot, after all asynchronous tasks finish.
   A slot is reusable only inside this worker. Eviction occurs at admission. -/
def retain (h : History) (snap : InitialSnapshot) : History := Id.run do
  if h.slots.any (fun s => s.snap.ictx.inputString == snap.ictx.inputString) then return h
  let i := h.next
  let addr : Address := ⟨i.toUInt32, snap.ictx.inputString.utf8ByteSize.toUInt32, 0, 0⟩
  let slot : Slot := ⟨snap, addr⟩
  let slots := if i < h.slots.size then h.slots.setIfInBounds i slot else h.slots.push slot
  return ⟨slots, (move h.cursor.particle addr).fwd h.cursor, (i + 1) % capacity⟩

/-- Exact text comparison is authoritative. An address only selects a slot. -/
def restore (h : History) (text : String) : Option (History × InitialSnapshot) :=
  match h.slots.find? (fun s => s.snap.ictx.inputString == text) with
  | none => none
  | some hit =>
    let cursor := (move h.cursor.particle hit.addr).fwd h.cursor
    match h.slots[cursor.particle.w0.toNat]? with
    | none => none
    | some slot =>
      if slot.snap.ictx.inputString == text then some ({ h with cursor }, slot.snap)
      else none

theorem restore_exact (h : History) (text : String) (next : History)
    (snap : InitialSnapshot) (ok : restore h text = some (next, snap)) :
    snap.ictx.inputString = text := by
  unfold restore at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> simp_all

#print axioms restore_exact

/-- Rank candidates by common bytes. This score never indexes into a string. -/
@[extern "glean_prefix_bytes"]
opaque commonBytes (a b : @& String) : USize

/-- A new branch starts from the nearest checked text. Lean decides what can
    be reused, including command lookahead, syntax and tactic invalidation. -/
def nearest (h : History) (base : InitialSnapshot) (text : String) : InitialSnapshot :=
  (h.slots.foldl (fun (best, score) slot =>
    let n := commonBytes slot.snap.ictx.inputString text
    if n > score then (slot.snap, n) else (best, score))
    (base, commonBytes base.ictx.inputString text)).1

abbrev Ready := IO.Ref (History × Option InitialSnapshot)

def complete (bank : Ready) (snap : InitialSnapshot) : BaseIO Unit := do
  if snap.processedResult.get.isSome && (waitForFinalCmdState? snap).isSome then
    bank.modify fun (h, _) => (retain h snap, some snap)

/-- Retain the normal cancellation path for in-flight edits. Once reporting
    completes, a document can return to any retained branch in one exchange. -/
def processor (bank : Ready) (process : Option InitialSnapshot → ProcessingM InitialSnapshot)
    (traceHits : Bool) : BaseIO (Parser.InputContext → BaseIO InitialSnapshot) := do
  let last ← IO.mkRef (none : Option InitialSnapshot)
  return fun ictx => do
    let old ← last.get
    let (h, done) ← bank.get
    let mut parent := old
    if let some prev := old then
      if let some finished := done then
        if prev.ictx.inputString == finished.ictx.inputString then
          if let some (next, snap) := restore h ictx.inputString then
            bank.set (next, some snap)
            last.set (some snap)
            if traceHits then
              discard <| (IO.eprintln "glean editor restore").toBaseIO
            return snap
          parent := some (nearest h prev ictx.inputString)
    bank.modify fun (recent, _) => (recent, none)
    let snap ← process parent { ictx with }
    last.set (some snap)
    return snap

end Glean.Editor
