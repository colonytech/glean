import quantum_wide_phase
import quantum_product_scan
import glean.step

namespace Glean.Quantum.CyclotomicRow

open Coeff ControlledT Cyclotomic NatLimbs WideProduct leanonme.cavity_core

def term_index (lane term : Fin 4) : Fin 4 :=
  ⟨(lane.val + 4 - term.val) % 4, Nat.mod_lt _ (by decide)⟩

def signed_term (gate source : SignedAmp) (lane term : Fin 4) : Signed :=
  signed_product (wide_stage (gate.lane term) (decide (lane.val < term.val)))
    (source.lane (term_index lane term))

def term_number (n : Nat) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

def row_subtotal (gate source : SignedAmp) (lane : Fin 4) : Nat → Signed
  | 0 => pack 0
  | n + 1 => add (row_subtotal gate source lane n) (signed_term gate source lane (term_number n))

theorem signed_term_value (gate source : SignedAmp) (lane term : Fin 4) :
    value (signed_term gate source lane term) =
      (if lane.val < term.val then -value (gate.lane term) else value (gate.lane term)) *
      value (source.lane (term_index lane term)) := by
  simp [signed_term, signed_product_exact, wide_stage_value]

theorem exact_wide_coordinate (gate source : SignedAmp) (lane : Fin 4) :
    value (row_subtotal gate source lane 4) = coordinate (gate.value.mul source.value) lane := by
  have fin3 : (3 : Fin 4).val = 3 := by decide
  rcases lane with ⟨slot, fits⟩
  have known : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by omega
  rcases known with h | h | h | h <;> subst slot <;>
    simp [row_subtotal, signed_term_value, value_add, value_pack, term_number, term_index,
      SignedAmp.lane, SignedAmp.value, coordinate, Amp.mul, Int.sub_eq_add_neg, Int.neg_mul,
      Int.add_assoc, fin3]

theorem exact_wide_coordinate_shape (gate source : SignedAmp) (lane : Fin 4) :
    row_subtotal gate source lane 4 = pack (coordinate (gate.value.mul source.value) lane) := by
  apply value_injective
  rw [exact_wide_coordinate, value_pack]

theorem retained_next_subtotal (gate source : SignedAmp) (lane : Fin 4) (step : Nat) :
    let prior := row_subtotal gate source lane step
    let term := signed_term gate source lane (term_number step)
    Sum.composed_digits prior term = (row_subtotal gate source lane (step + 1)).limbs ∧
      (Dispatch.native_plan prior term).negative =
        (row_subtotal gate source lane (step + 1)).negative := by
  exact ⟨Sum.composed_digits_exact _ _, Sum.composed_sign_exact _ _⟩

private theorem abs_is_magnitude (source : Signed) : (value source).natAbs = decode source.limbs := by
  cases sign : source.negative <;> simp [value, sign]

private theorem fit_width (source : Signed) (width : Nat) (fits : decode source.limbs < base ^ width) :
    source.limbs.length ≤ width := by
  by_cases bound : source.limbs.length ≤ width
  · exact bound
  · have nonempty : source.limbs ≠ [] := by
      intro empty
      simp [empty] at bound
    have physical := magnitude_floor source.limbs source.normalized nonempty
    have logical := Nat.pow_le_pow_right base_positive (show width ≤ source.limbs.length - 1 by omega)
    omega

theorem signed_term_bound (gate source : SignedAmp) (lane entry : Fin 4) (gate_pitch source_pitch : Nat)
    (first : ∀ i : Fin 4, (gate.lane i).limbs.length ≤ gate_pitch)
    (second : ∀ i : Fin 4, (source.lane i).limbs.length ≤ source_pitch) :
    (value (signed_term gate source lane entry)).natAbs < base ^ (gate_pitch + source_pitch) := by
  rw [signed_term_value, Int.natAbs_mul, Nat.pow_add]
  have left_bound : (value (gate.lane entry)).natAbs < base ^ gate_pitch := by
    rw [abs_is_magnitude]
    exact Nat.lt_of_lt_of_le (magnitude_below _ (gate.lane entry).normalized)
      (Nat.pow_le_pow_right base_positive (first entry))
  have right_bound : (value (source.lane (term_index lane entry))).natAbs < base ^ source_pitch := by
    rw [abs_is_magnitude]
    exact Nat.lt_of_lt_of_le (magnitude_below _ (source.lane (term_index lane entry)).normalized)
      (Nat.pow_le_pow_right base_positive (second (term_index lane entry)))
  by_cases neg : lane.val < entry.val <;>
    simp only [neg, ite_true, ite_false, Int.natAbs_neg] <;>
    exact Nat.mul_lt_mul_of_lt_of_lt left_bound right_bound

theorem subtotal_budget (gate source : SignedAmp) (lane : Fin 4) (gate_pitch source_pitch : Nat)
    (first : ∀ i : Fin 4, (gate.lane i).limbs.length ≤ gate_pitch)
    (second : ∀ i : Fin 4, (source.lane i).limbs.length ≤ source_pitch) (step : Nat) :
    (value (row_subtotal gate source lane step)).natAbs ≤ step * base ^ (gate_pitch + source_pitch) := by
  induction step with
  | zero => simp [row_subtotal, value_pack]
  | succ n ih =>
    rw [row_subtotal, value_add, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add ih (Nat.le_of_lt (signed_term_bound gate source lane (term_number n) gate_pitch source_pitch first second)))

theorem subtotal_extent (gate source : SignedAmp) (lane : Fin 4) (gate_pitch source_pitch : Nat)
    (first : ∀ i : Fin 4, (gate.lane i).limbs.length ≤ gate_pitch)
    (second : ∀ i : Fin 4, (source.lane i).limbs.length ≤ source_pitch)
    (step : Nat) (four : step ≤ 4) :
    (row_subtotal gate source lane step).limbs.length ≤ gate_pitch + source_pitch + 1 := by
  apply fit_width
  rw [← abs_is_magnitude, Nat.pow_succ]
  have numer := subtotal_budget gate source lane gate_pitch source_pitch first second step
  have lt_base : step < base := Nat.lt_of_le_of_lt four (by decide)
  have room := Nat.mul_lt_mul_of_pos_right lt_base (Nat.pow_pos base_positive (n := gate_pitch + source_pitch))
  exact Nat.lt_of_le_of_lt numer (by simpa only [Nat.mul_comm] using room)

theorem subtotal_rows_fit (pitch row digit : Nat) (inside_row : row ≤ 4)
    (inside_digit : digit < pitch) (capacity : 5 * pitch ≤ base) :
    row * pitch + digit < base := by
  have earlier := Nat.mul_le_mul_right pitch inside_row
  omega

theorem subtotal_rows_separate (pitch row old new : Nat) (inside : old < pitch) :
    row * pitch + old < (row + 1) * pitch + new :=
  phase_slots_disjoint pitch row (row + 1) old new (Nat.lt_succ_self row) inside

/-- the emitted term uses the kernel return for both arithmetic preparations and their inverse. -/
def prepares_term (stage_product multiply stage_sum sum : glean.St) : glean.St :=
  .all [stage_product, multiply, stage_product.back, stage_sum, sum]

theorem generated_term_returns (D : glean.Decl) (L : glean.Looks)
    (stage_product multiply stage_sum sum : glean.St) (r : glean.Names) (t : glean.Tables) (w : glean.World)
    (ok : (prepares_term stage_product multiply stage_sum sum).ok D = true)
    (fits : D.fits w)
    (sound : (prepares_term stage_product multiply stage_sum sum).sound D L r t w) :
    let code := prepares_term stage_product multiply stage_sum sum
    code.back.run D L r t (code.run D L r t w) = w :=
  glean.returns D L _ ok r t w fits sound

theorem retained_cavity_coordinate (gate source : SignedAmp) (lane : Fin 4) (entry : unified_cavity) :
    let kept := row_subtotal gate source lane 4
    let path := add_transition kept
    (path.fwd entry).light_accum = entry.light_accum + coordinate (gate.value.mul source.value) lane ∧
      path.rev (path.fwd entry) = entry ∧
      path.fwd (path.rev entry) = entry ∧
      (cavity_confined entry → cavity_confined (path.fwd entry)) := by
  dsimp only
  refine ⟨?_, (add_transition _).h_left_inv entry, (add_transition _).h_right_inv entry,
    (add_transition _).h_preserves_confinement entry⟩
  change entry.light_accum + value (row_subtotal gate source lane 4) = _
  rw [exact_wide_coordinate]

#print axioms signed_term_value
#print axioms exact_wide_coordinate
#print axioms exact_wide_coordinate_shape
#print axioms retained_next_subtotal
#print axioms signed_term_bound
#print axioms subtotal_extent
#print axioms subtotal_rows_fit
#print axioms subtotal_rows_separate
#print axioms generated_term_returns
#print axioms retained_cavity_coordinate

end Glean.Quantum.CyclotomicRow
