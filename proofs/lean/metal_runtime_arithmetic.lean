import quantum_binary_division

namespace Glean.MetalRuntimeArithmetic

open Glean.Quantum.Coeff Glean.Quantum.NatLimbs

def machineStep (extent divisor remainder : Nat) (next : Bool) : Bool × Nat :=
  let moved := remainder * 2 + bit_value next
  let word := moved % extent
  if extent ≤ moved ∨ divisor ≤ word then
    (true, (word + extent - divisor) % extent)
  else
    (false, word)

theorem single_step (extent d r : Nat) (next : Bool) (inside : d < extent) (bound : r < d) :
    machineStep extent d r next = restoring_step d r next := by
  have next_fits : bit_value next ≤ 1 := by cases next <;> decide
  let moved := r * 2 + bit_value next
  have fits : moved < 2 * d := by dsimp [moved]; omega
  change (if extent ≤ moved ∨ d ≤ moved % extent then
    (true, (moved % extent + extent - d) % extent) else (false, moved % extent)) =
    (if d ≤ moved then (true, moved - d) else (false, moved))
  by_cases carried : extent ≤ moved
  · have low : moved - extent < extent := by omega
    have digit : moved % extent = moved - extent := by
      rw [Nat.mod_eq_sub_mod carried, Nat.mod_eq_of_lt low]
    have restored : moved - d < extent := by omega
    simp [carried, (show d ≤ moved by omega), digit, Nat.mod_eq_of_lt restored]
  · have word : moved % extent = moved := Nat.mod_eq_of_lt (by omega)
    by_cases admits : d ≤ moved
    · have reduced : moved - d < extent := by omega
      have eq : moved + extent - d = moved - d + extent := by omega
      simp [carried, admits, word, eq, Nat.mod_eq_of_lt reduced]
    · simp [carried, admits, word]

theorem terminal_division (value divisor width : Nat) (nonzero : 0 < divisor) (fits : value < 2^width) :
    binary_division (fun i => value.testBit (width - 1 - i)) divisor width =
      (value / divisor, value % divisor) ∧ value / divisor < 2^width :=
  ⟨divides_natural value divisor width nonzero fits,
   Nat.lt_of_le_of_lt (Nat.div_le_self value divisor) fits⟩

theorem normalized_remainder_tick (y r : Nat) (reduced : r < y)
    (bit : Bool) :
    (r * 2 + bit_value bit) % y =
      (restoring_step y r bit).2 := by
  by_cases h : y ≤ r * 2 + bit_value bit
  · have next_fits : bit_value bit ≤ 1 := by cases bit <;> decide
    have reduced₂ : r * 2 + bit_value bit - y < y := by omega
    unfold restoring_step
    rw [ite_eq_left h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt reduced₂]
  · unfold restoring_step
    rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

#print axioms single_step
#print axioms terminal_division
#print axioms normalized_remainder_tick

end Glean.MetalRuntimeArithmetic
