import quantum_index

namespace Glean.Quantum.NativeLiteral

open NatLimbs leanonme.cavity_core

def signed_limit : Nat := 2 ^ 63

def unsigned_word (n : Nat) : Bool := decide (signed_limit ≤ n ∧ n < base)

theorem unsigned_word_exact (n : Nat) : unsigned_word n = true ↔ signed_limit ≤ n ∧ n < base := by
  simp [unsigned_word]

theorem high_word_exact (n : Nat) (well_formed : unsigned_word n = true) :
    (UInt64.ofNat n).toNat = n := by
  have bound := ((unsigned_word_exact n).mp well_formed).2
  exact Nat.mod_eq_of_lt bound

theorem high_limb_cavity (n : Nat) (well_formed : unsigned_word n = true)
    (entry : unified_cavity) :
    ∃ transition : cavity_transition,
      let moved := transition.fwd entry
      moved.particle.w0.toNat + 2 ^ 32 * moved.particle.w1.toNat = n ∧
        transition.rev moved = entry ∧
        (cavity_confined entry → cavity_confined moved) := by
  let word := read (encode n) 0
  let target : Glean.Address := ⟨UInt32.ofNat word.toNat, UInt32.ofNat (word.toNat / 2 ^ 32), 0, 0⟩
  have observed := cavity_limb_read n 0 entry
  refine ⟨Glean.move entry.particle target, ?_, observed.2.1, observed.2.2⟩
  have value := observed.1
  change ((Glean.move entry.particle target).fwd entry).particle.w0.toNat +
    2 ^ 32 * ((Glean.move entry.particle target).fwd entry).particle.w1.toNat = n / base ^ 0 % base at value
  have bound := ((unsigned_word_exact n).mp well_formed).2
  simpa only [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt bound] using value

theorem extreme_words : unsigned_word (2 ^ 63) = true ∧ unsigned_word (2 ^ 64 - 1) = true := by
  decide

#print axioms unsigned_word_exact
#print axioms high_word_exact
#print axioms high_limb_cavity
#print axioms extreme_words

end Glean.Quantum.NativeLiteral
