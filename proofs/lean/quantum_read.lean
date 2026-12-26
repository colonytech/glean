import quantum_boundary
import quantum_native_phase

namespace Glean.Quantum.Readout

open leanonme.cavity_core
open glean.quantum_return

abbrev Record := Fin 5 → BitVec 64
abbrev Recipients := Nat → Record

def word (world : World) (arity address : Nat) : Record :=
  let amp := world.reads arity address
  fun i => BitVec.ofInt 64 (match i with
    | 0 => amp.a | 1 => amp.b | 2 => amp.c | 3 => amp.d | _ => world.weight)

def retain (world : World) (arity address recipient : Nat) (entry : Recipients) : Recipients :=
  fun r i => if r = recipient then entry r i ^^^ word world arity address i else entry r i

theorem exact_word (world : World) (arity address recipient : Nat) (entry : Recipients) (i : Fin 5) :
    retain world arity address recipient entry recipient i =
      entry recipient i ^^^ word world arity address i := by
  simp [retain]

theorem other_recipient (world : World) (arity address recipient other : Nat)
    (different : other ≠ recipient) (entry : Recipients) :
    retain world arity address recipient entry other = entry other := by
  funext i
  simp [retain, different]

theorem returns (world : World) (arity address recipient : Nat) (entry : Recipients) :
    retain world arity address recipient (retain world arity address recipient entry) = entry := by
  funext r i
  by_cases selected : r = recipient <;> simp [retain, selected, BitVec.xor_assoc]

theorem cavity_copy (transition : cavity_transition) (ending : unified_cavity → World)
    (arity address : Nat) (i : Fin 5) (entry : unified_cavity) (held : BitVec 64) :
    observe_return transition (fun s => word (ending s) arity address i) entry held =
      (entry, held ^^^ word (ending (transition.fwd entry)) arity address i) :=
  observe_return_exact transition _ entry held

theorem phased_record : (word NativePhase.mixed 3 6 2).toInt = 3 ∧
    (word NativePhase.mixed 3 6 4).toInt = 50 ∧
    (word NativePhase.mixed 3 5 2).toInt = 0 := by decide

#print axioms exact_word
#print axioms other_recipient
#print axioms returns
#print axioms cavity_copy
#print axioms phased_record

end Glean.Quantum.Readout
