import quantum_index

namespace Glean.HostRequest

open leanonme.cavity_core Quantum.NatLimbs

inductive Port where | file | clock | input
  deriving DecidableEq

inductive Way where | out | back
  deriving DecidableEq

structure Crossing where
  journey : Nat
  number : Nat
  port : Port
  deriving DecidableEq

structure Request where
  offset : Nat
  length : Nat
  deriving DecidableEq

structure Response where
  status : Nat
  ticks : Nat
  bytes : List UInt8

structure Record where
  request : Request
  response : Response

abbrev Journal := Crossing → Option Record

def remember (journal : Journal) (here : Crossing) (record : Record) : Journal :=
  fun key => if key = here then some record else journal key

structure Result where
  journal : Journal
  response : Option Response
  presents : Bool

def cross (journal : Journal) (here : Crossing) (way : Way) (request : Request) (received : Response) : Result :=
  match journal here with
  | some record =>
    ⟨journal, if request = record.request then some record.response else none, false⟩
  | none =>
    match way with
    | .out => ⟨remember journal here ⟨request, received⟩, some received, true⟩
    | .back => ⟨journal, none, false⟩

theorem first_delivery (journal : Journal) (here : Crossing) (request : Request)
    (received : Response) (new : journal here = none) :
    let step := cross journal here .out request received
    step.presents = true ∧ step.response = some received ∧ step.journal here = some ⟨request, received⟩ := by
  simp [cross, new, remember]

theorem replay_exact (journal : Journal) (here : Crossing) (way : Way) (record : Record)
    (later : Response) (logged : journal here = some record) :
    cross journal here way record.request later = ⟨journal, some record.response, false⟩ := by
  simp [cross, logged]

theorem reverse_without_delivery (journal : Journal) (here : Crossing) (request : Request)
    (later : Response) : (cross journal here .back request later).presents = false := by
  unfold cross
  split <;> rfl

theorem same_number_different_request (journal : Journal) (here : Crossing) (way : Way)
    (record : Record) (request : Request) (later : Response) (logged : journal here = some record)
    (different : request ≠ record.request) :
    cross journal here way request later = ⟨journal, none, false⟩ := by
  simp [cross, logged, different]

theorem other_crossing (journal : Journal) (here other : Crossing) (way : Way) (request : Request)
    (received : Response) (different : other ≠ here) :
    (cross journal here way request received).journal other = journal other := by
  unfold cross
  split
  · rfl
  · cases way <;> simp [remember, different]

theorem exact_one_presentation (journal : Journal) (here : Crossing) (request : Request)
    (received later : Response) (way : Way) (new : journal here = none) :
    let forward := cross journal here .out request received
    let second := cross forward.journal here way request later
    forward.presents = true ∧ second.presents = false ∧ second.response = some received := by
  have once := first_delivery journal here request received new
  have repeats := replay_exact (cross journal here .out request received).journal here way ⟨request, received⟩ later once.2.2
  simp only [repeats]
  exact ⟨once.1, trivial, trivial⟩

/-- the event number uses the same normalized limbs and actual reversible cavity visit. -/
theorem cavity_event_word (here : Crossing) (index : Nat) (entry : unified_cavity) :
    let word := read (encode here.number) index
    let target : Glean.Address := ⟨UInt32.ofNat word.toNat, UInt32.ofNat (word.toNat / 2 ^ 32), 0, 0⟩
    let step := Glean.move entry.particle target
    let moved := step.fwd entry
    moved.particle.w0.toNat + 2 ^ 32 * moved.particle.w1.toNat = here.number / base ^ index % base ∧
      step.rev moved = entry ∧ (cavity_confined entry → cavity_confined moved) :=
  cavity_limb_read here.number index entry

#print axioms first_delivery
#print axioms replay_exact
#print axioms reverse_without_delivery
#print axioms same_number_different_request
#print axioms other_crossing
#print axioms exact_one_presentation
#print axioms cavity_event_word

end Glean.HostRequest
