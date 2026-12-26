import quantum_binary_driver
import quantum_matrix

namespace Glean.Quantum.SignedDivision

open Coeff NatLimbs MatrixRoundtrip

def exact_quotient (source : Signed) (divisor words : Nat) : Option Signed :=
  let bits := fun position => (decode source.limbs).testBit (words * 64 - 1 - position)
  let quotient := division_input (packed_block (quotient_bit_at bits divisor)) words
  let remainder := (binary_division bits divisor (words * 64)).2
  if remainder = 0 then some (from_parts source.negative quotient) else none

theorem exact_quotient_read (source : Signed) (divisor words : Nat)
    (positive : 0 < divisor) (fits : decode source.limbs < 2 ^ (words * 64)) :
    exact_quotient source divisor words =
      if decode source.limbs % divisor = 0
      then some (from_parts source.negative (decode source.limbs / divisor))
      else none := by
  dsimp only [exact_quotient]
  rw [(driver_outputs _ _ _ positive fits).1, (driver_outputs _ _ _ positive fits).2]

theorem quotient_clears_scaled (source : Int) (divisor words : Nat)
    (positive : 0 < divisor) (fits : ((divisor : Int) * source).natAbs < 2 ^ (words * 64)) :
    exact_quotient (pack ((divisor : Int) * source)) divisor words = some (pack source) := by
  have read_magnitude : decode (pack ((divisor : Int) * source)).limbs =
      ((divisor : Int) * source).natAbs := by
    simp [pack, from_parts, decode_encode]
  have positive_int : 0 < (divisor : Int) := by omega
  have same_sign : (divisor : Int) * source < 0 ↔ source < 0 := by
    constructor
    · intro negative
      by_cases sign : source < 0
      · exact sign
      · exact False.elim ((Int.not_lt.mpr (Int.mul_nonneg (Int.le_of_lt positive_int) (Int.not_lt.mp sign))) negative)
    · exact Int.mul_neg_of_pos_of_neg positive_int
  have magnitude : ((divisor : Int) * source).natAbs = divisor * source.natAbs := by
    simp [Int.natAbs_mul]
  have source_fits : decode (pack ((divisor : Int) * source)).limbs < 2 ^ (words * 64) := by
    rwa [read_magnitude]
  rw [exact_quotient_read _ _ _ positive source_fits, read_magnitude, magnitude]
  simp only [Nat.mul_mod_right, Nat.mul_div_cancel_left _ positive]
  change some (from_parts (pack ((divisor : Int) * source)).negative source.natAbs) =
      some (from_parts (decide (source < 0)) source.natAbs)
  by_cases zero : source.natAbs = 0
  · simp [from_parts, zero]
  · have nonzero : divisor * source.natAbs ≠ 0 :=
      Nat.mul_ne_zero (Nat.ne_of_gt positive) zero
    have sign : (pack ((divisor : Int) * source)).negative = decide (source < 0) := by
      change (if ((divisor : Int) * source).natAbs = 0 then false
        else decide ((divisor : Int) * source < 0)) = decide (source < 0)
      rw [magnitude, ite_eq_right nonzero]
      simp only [same_sign]
    rw [sign]

def lane_value (lane : Fin 4) (a : Amp) : Int :=
  match lane.val with
  | 0 => a.a
  | 1 => a.b
  | 2 => a.c
  | _ => a.d

theorem lane_scale (lane : Fin 4) (factor : Int) (value : Amp) :
    lane_value lane (scale factor value) = factor * lane_value lane value := by
  unfold lane_value
  split <;> rfl

theorem scaled_adjoint_coordinates {n : Nat} (matrix : Matrix n) (divisor : Nat)
    (positive : 0 < divisor)
    (left : multiply (adjoint matrix) matrix = scaledIdentity n (divisor : Int))
    (right : multiply matrix (adjoint matrix) = scaledIdentity n (divisor : Int))
    (before : Vector n) (entry : Fin n) (lane : Fin 4) (words : Nat)
    (fits : ((divisor : Int) * lane_value lane (before entry)).natAbs < 2 ^ (words * 64)) :
    exact_quotient (pack (lane_value lane (applyMatrix (adjoint matrix) (applyMatrix matrix before) entry)))
      divisor words = some (pack (lane_value lane (before entry))) ∧
    exact_quotient (pack (lane_value lane (applyMatrix matrix (applyMatrix (adjoint matrix) before) entry)))
      divisor words = some (pack (lane_value lane (before entry))) := by
  obtain ⟨forward, backward⟩ := scaled_roundtrips matrix (divisor : Int) left right before
  rw [forward, backward]
  simp only [scaled, lane_scale]
  exact ⟨quotient_clears_scaled _ _ _ positive fits, quotient_clears_scaled _ _ _ positive fits⟩

theorem exact_quotient_no_negative_zero (source result : Signed) (divisor words : Nat)
    (_observed : exact_quotient source divisor words = some result) :
    result.limbs = [] → result.negative = false := by
  exact result.zero_sign

#print axioms exact_quotient_read
#print axioms quotient_clears_scaled
#print axioms lane_scale
#print axioms scaled_adjoint_coordinates
#print axioms exact_quotient_no_negative_zero
end Glean.Quantum.SignedDivision
