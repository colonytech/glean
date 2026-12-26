import quantum_division

namespace Glean.Quantum.Coeff

open NatLimbs leanonme.cavity_core

def present_word (digit : UInt64) : Nat :=
  if digit.toNat = 0 then 0 else 1

/-- count from the first nonzero word, including any subsequent zero words. -/
def trims_quotient (digits : Nat → UInt64) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let prior := trims_quotient digits n
    let seen := prior.1 + present_word (digits n)
    (seen, prior.2 + (if seen = 0 then 0 else 1))

private theorem append_extent (prior digit : Nat) (fits : digit < base) :
    (encode (prior * base + digit)).length =
      (encode prior).length + (if prior = 0 ∧ digit = 0 then 0 else 1) := by
  by_cases empty : prior * base + digit = 0
  · have zero := Nat.add_eq_zero_iff.mp empty
    have left := (Nat.mul_eq_zero.mp zero.1).resolve_right (Nat.ne_of_gt base_positive)
    simp [left, zero.2]
  · have parts : ¬ (prior = 0 ∧ digit = 0) := by
      rintro ⟨rfl, rfl⟩
      exact empty (by simp)
    have high : (prior * base + digit) / base = prior := by
      rw [Nat.mul_comm prior base, Nat.add_comm, Nat.add_mul_div_left _ _ base_positive,
        Nat.div_eq_of_lt fits, Nat.zero_add]
    rw [encode_positive _ (Nat.pos_of_ne_zero empty), List.length_cons, high, ite_eq_right parts]

theorem trims_canonically (digits : Nat → UInt64) (width : Nat) :
    let result := trims_quotient digits width
    (result.1 = 0 ↔ division_input digits width = 0) ∧
      result.2 = (encode (division_input digits width)).length := by
  induction width with
  | zero => simp [trims_quotient, division_input]
  | succ n ih =>
    let prior := trims_quotient digits n
    let digit := digits n
    have seen :
        prior.1 + present_word digit = 0 ↔
          division_input digits n = 0 ∧ digit.toNat = 0 := by
      rw [Nat.add_eq_zero_iff, ih.1]
      by_cases empty : digit.toNat = 0 <;> simp [present_word, empty]
    have number :
        division_input digits n * base + digit.toNat = 0 ↔
          division_input digits n = 0 ∧ digit.toNat = 0 := by
      rw [Nat.add_eq_zero_iff, Nat.mul_eq_zero]
      simp [Nat.ne_of_gt base_positive]
    simp only [trims_quotient, division_input]
    refine ⟨seen.trans number.symm, ?_⟩
    rw [ih.2, append_extent _ _ digit.toNat_lt]
    by_cases empty : division_input digits n = 0 ∧ digit.toNat = 0
    · rw [ite_eq_left (seen.mpr empty), ite_eq_left empty]
    · rw [ite_eq_right (fun h => empty (seen.mp h)), ite_eq_right empty]

theorem trim_counters_fit (digits : Nat → UInt64) (width : Nat) :
    let trimmed := trims_quotient digits width
    trimmed.1 ≤ width ∧ trimmed.2 ≤ width := by
  induction width with
  | zero => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | succ n ih =>
    let prior := trims_quotient digits n
    have word_bit : present_word (digits n) ≤ 1 := by
      unfold present_word
      split <;> decide
    have seen_bit : (if prior.1 + present_word (digits n) = 0 then 0 else 1 : Nat) ≤ 1 := by
      split <;> decide
    exact ⟨Nat.add_le_add ih.1 word_bit, Nat.add_le_add ih.2 seen_bit⟩

def next_trim_words (seen used digit : UInt64) : UInt64 × UInt64 :=
  let next := seen + (if 0 < digit then 1 else 0)
  (next, used + (if 0 < next then 1 else 0))

private theorem present_exact (digit : UInt64) :
    (if 0 < digit then (1 : UInt64) else 0).toNat = present_word digit := by
  by_cases empty : digit.toNat = 0
  · have absent : ¬ (0 : UInt64) < digit := by
      intro h
      have positive : 0 < digit.toNat := UInt64.lt_iff_toNat_lt.mp h
      omega
    rw [ite_eq_right absent, present_word, ite_eq_left empty]
    rfl
  · have positive : (0 : UInt64) < digit := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero empty)
    rw [ite_eq_left positive, present_word, ite_eq_right empty]
    rfl

private theorem bump (counter digit : UInt64) (room : counter.toNat + 1 < base) :
    (counter + (if 0 < digit then (1 : UInt64) else 0)).toNat =
      counter.toNat + present_word digit := by
  have bit : present_word digit ≤ 1 := by
    unfold present_word
    split <;> decide
  have bound := Nat.lt_of_le_of_lt (Nat.add_le_add_left bit counter.toNat) room
  rw [UInt64.toNat_add, present_exact,
    Nat.mod_eq_of_lt (show counter.toNat + present_word digit < 2 ^ 64 from bound)]

theorem native_trim_exact (seen used digit : UInt64)
    (seen_room : seen.toNat + 1 < base) (used_room : used.toNat + 1 < base) :
    let next := next_trim_words seen used digit
    next.1.toNat = seen.toNat + present_word digit ∧
      next.2.toNat = used.toNat + (if seen.toNat + present_word digit = 0 then 0 else 1) := by
  simp only [next_trim_words]
  refine ⟨bump seen digit seen_room, ?_⟩
  rw [bump used _ used_room, present_word, bump seen digit seen_room]

def native_trims (digits : Nat → UInt64) : Nat → UInt64 × UInt64
  | 0 => (0, 0)
  | n + 1 =>
    let prior := native_trims digits n
    next_trim_words prior.1 prior.2 (digits n)

theorem native_trims_refine (digits : Nat → UInt64) (width : Nat) (fits : width < base) :
    let native := native_trims digits width
    let logical := trims_quotient digits width
    native.1.toNat = logical.1 ∧ native.2.toNat = logical.2 := by
  induction width with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have prior := ih (Nat.lt_trans (Nat.lt_succ_self n) fits)
    have bounds := trim_counters_fit digits n
    let native := native_trims digits n
    have seen : native.1.toNat + 1 < base := by
      rw [prior.1]
      exact Nat.lt_of_le_of_lt (Nat.succ_le_succ bounds.1) fits
    have used : native.2.toNat + 1 < base := by
      rw [prior.2]
      exact Nat.lt_of_le_of_lt (Nat.succ_le_succ bounds.2) fits
    simpa only [native, native_trims, trims_quotient, prior.1, prior.2] using
      native_trim_exact native.1 native.2 (digits n) seen used

def quotient_digit (words : Nat → UInt64) (divisor : UInt64) (position : Nat) : UInt64 :=
  (divides_word divisor (division_scan words divisor position).2 (words position)).1

theorem quotient_stream (words : Nat → UInt64) (divisor : UInt64) (width : Nat) :
    division_input (quotient_digit words divisor) width = (division_scan words divisor width).1 := by
  induction width with
  | zero => rfl
  | succ n ih => rw [division_input, ih, division_scan, quotient_digit]

theorem quotient_extent_exact (words : Nat → UInt64) (divisor : UInt64) (width : Nat) :
    (trims_quotient (quotient_digit words divisor) width).2 =
      (encode (division_scan words divisor width).1).length := by
  rw [(trims_canonically (quotient_digit words divisor) width).2, quotient_stream]

theorem rational_numerator_extent (source : Fraction) (words : Nat → UInt64) (divisor : UInt64)
    (width : Nat) (input_exact : division_input words width = decode source.numerator.limbs)
    (factor : divisor.toNat = (reduce source).factor) (small : divisor.toNat ≤ division_unit) :
    (trims_quotient (quotient_digit words divisor) width).2 =
      (reduce source).fraction.numerator.limbs.length := by
  have result := rational_numerator_quotient source words divisor width input_exact factor small
  rw [quotient_extent_exact, result.1, encode_decode _ (reduce source).fraction.numerator.normalized]

theorem rational_denominator_extent (source : Fraction) (words : Nat → UInt64) (divisor : UInt64)
    (width : Nat) (input_exact : division_input words width = source.denominator)
    (factor : divisor.toNat = (reduce source).factor) (small : divisor.toNat ≤ division_unit) :
    (trims_quotient (quotient_digit words divisor) width).2 =
      (encode (reduce source).fraction.denominator).length := by
  have result := rational_denominator_quotient source words divisor width input_exact factor small
  rw [quotient_extent_exact, result.1]

theorem cavity_normalized_quotient (words : Nat → UInt64) (divisor : UInt64) (width index : Nat)
    (entry : unified_cavity) :
    let quotient := (division_scan words divisor width).1
    let extent := (trims_quotient (quotient_digit words divisor) width).2
    let word := read (encode quotient) index
    let path := Glean.move entry.particle
      ⟨UInt32.ofNat word.toNat, UInt32.ofNat (word.toNat / 2 ^ 32), 0, 0⟩
    let output := path.fwd entry
    extent = (encode quotient).length ∧
      output.particle.w0.toNat + 2 ^ 32 * output.particle.w1.toNat =
        quotient / base ^ index % base ∧
      path.rev output = entry ∧ (cavity_confined entry → cavity_confined output) :=
  ⟨quotient_extent_exact words divisor width, cavity_quotient_read words divisor width index entry⟩

#print axioms trims_canonically
#print axioms trim_counters_fit
#print axioms native_trim_exact
#print axioms native_trims_refine
#print axioms quotient_stream
#print axioms quotient_extent_exact
#print axioms rational_numerator_extent
#print axioms rational_denominator_extent
#print axioms cavity_normalized_quotient

end Glean.Quantum.Coeff
