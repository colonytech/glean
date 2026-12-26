import model

namespace glean.quantum_return

open leanonme.cavity_core

/-- a declared result width fixes the output carrier before the source is chosen. -/
def observe_return {bits : Nat} (transition : cavity_transition)
    (readout : unified_cavity → BitVec bits) (entry : unified_cavity) (held : BitVec bits) :
    unified_cavity × BitVec bits :=
  let ending := transition.fwd entry
  (transition.rev ending, held ^^^ readout ending)

theorem observe_return_exact {bits : Nat} (transition : cavity_transition)
    (readout : unified_cavity → BitVec bits) (entry : unified_cavity) (held : BitVec bits) :
    observe_return transition readout entry held =
      (entry, held ^^^ readout (transition.fwd entry)) := by
  change (transition.rev (transition.fwd entry), held ^^^ readout (transition.fwd entry)) = _
  rw [transition.h_left_inv]

theorem observe_return_twice {bits : Nat} (transition : cavity_transition)
    (readout : unified_cavity → BitVec bits) (entry : unified_cavity) (held : BitVec bits) :
    let first := observe_return transition readout entry held
    observe_return transition readout first.1 first.2 = (entry, held) := by
  simp only [observe_return_exact, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem word_observation {bits : Nat} (n : Nat) (instruction : Fin n → cavity_transition)
    (readout : unified_cavity → BitVec bits) (entry : unified_cavity) (held : BitVec bits)
    (confined : cavity_confined entry) :
    let transition := cavity_word n instruction
    let observed := observe_return transition readout entry held
    cavity_confined (transition.fwd entry) ∧ cavity_confined observed.1 ∧
      observed.1 = entry ∧ observed.2 = held ^^^ readout (transition.fwd entry) := by
  dsimp only
  rw [observe_return_exact]
  exact ⟨cavity_word_confined n instruction entry confined, confined, rfl, rfl⟩

#print axioms observe_return_exact
#print axioms observe_return_twice
#print axioms word_observation

end glean.quantum_return
