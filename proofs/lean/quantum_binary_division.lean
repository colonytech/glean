import quantum_division_extent
import quantum_coeff_select

namespace Glean.Quantum.Coeff

open NatLimbs leanonme.cavity_core

def restoring_step (divisor remainder : Nat) (incoming : Bool) : Bool × Nat :=
  let moved := remainder * 2 + bit_value incoming
  if divisor ≤ moved then (true, moved - divisor) else (false, moved)

theorem restoring_step_exact (divisor remainder : Nat) (incoming : Bool) (reduced : remainder < divisor) :
    let result := restoring_step divisor remainder incoming
    bit_value result.1 * divisor + result.2 = remainder * 2 + bit_value incoming ∧ result.2 < divisor := by
  have allowed : bit_value incoming ≤ 1 := by cases incoming <;> decide
  dsimp only [restoring_step]
  split <;> simp [bit_value] at * <;> omega

def binary_input (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => binary_input bits n * 2 + bit_value (bits n)

def binary_division (bits : Nat → Bool) (divisor : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let prior := binary_division bits divisor n
    let next := restoring_step divisor prior.2 (bits n)
    (prior.1 * 2 + bit_value next.1, next.2)

theorem binary_decomposes (bits : Nat → Bool) (divisor : Nat) (positive : 0 < divisor) (width : Nat) :
    let answer := binary_division bits divisor width
    answer.1 * divisor + answer.2 = binary_input bits width ∧ answer.2 < divisor := by
  induction width with
  | zero => simpa [binary_input, binary_division] using positive
  | succ n ih =>
    let prior := binary_division bits divisor n
    let next := restoring_step divisor prior.2 (bits n)
    have word := restoring_step_exact divisor prior.2 (bits n) ih.2
    change (prior.1 * 2 + bit_value next.1) * divisor + next.2 =
      binary_input bits n * 2 + bit_value (bits n) ∧ next.2 < divisor
    refine ⟨?_, word.2⟩
    calc
      _ = (prior.1 * divisor) * 2 + (bit_value next.1 * divisor + next.2) := by
        rw [Nat.add_mul]
        ac_rfl
      _ = (prior.1 * divisor + prior.2) * 2 + bit_value (bits n) := by
        rw [word.1, Nat.add_mul, Nat.add_assoc]
      _ = _ := by rw [ih.1]

theorem binary_division_exact (bits : Nat → Bool) (divisor : Nat) (positive : 0 < divisor) (width : Nat) :
    let answer := binary_division bits divisor width
    answer.1 = binary_input bits width / divisor ∧ answer.2 = binary_input bits width % divisor := by
  have ⟨identity, bound⟩ := binary_decomposes bits divisor positive width
  rw [← identity, Nat.mul_comm _ divisor, Nat.add_comm, Nat.add_mul_div_left _ _ positive,
    Nat.div_eq_of_lt bound, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]
  exact ⟨rfl, rfl⟩

private theorem binary_input_agrees (left right : Nat → Bool) (width : Nat)
    (same : ∀ i, i < width → left i = right i) :
    binary_input left width = binary_input right width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    rw [binary_input, binary_input, same n (Nat.lt_succ_self n)]
    rw [ih (fun i hi => same i (Nat.lt_trans hi (Nat.lt_succ_self n)))]

private theorem low_bit_value (value : Nat) : bit_value (value.testBit 0) = value % 2 := by
  cases bit : value.testBit 0 with
  | false =>
    rw [Nat.mod_two_eq_zero_iff_testBit_zero.mpr bit]
    rfl
  | true =>
    rw [Nat.mod_two_eq_one_iff_testBit_zero.mpr bit]
    rfl

theorem binary_input_encoded (value width : Nat) :
    binary_input (fun position => value.testBit (width - 1 - position)) width = value % 2 ^ width := by
  induction width generalizing value with
  | zero => simp [binary_input, Nat.mod_one]
  | succ n ih =>
    have prior :
        binary_input (fun position => value.testBit (n + 1 - 1 - position)) n =
          binary_input (fun position => (value / 2).testBit (n - 1 - position)) n := by
      apply binary_input_agrees
      intro position inside
      have index : n + 1 - 1 - position = (n - 1 - position) + 1 := by omega
      simp only [index, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, Nat.div_div_eq_div_mul,
        Nat.mul_comm 2 (2 ^ (n - 1 - position))] <;> rfl
    have last : n + 1 - 1 - n = 0 := by omega
    rw [binary_input, prior, ih, last, low_bit_value, Nat.pow_succ,
      Nat.mul_comm (2 ^ n) 2, Nat.mod_mul]
    ac_rfl

theorem divides_natural (value divisor width : Nat) (positive : 0 < divisor) (fits : value < 2 ^ width) :
    binary_division (fun position => value.testBit (width - 1 - position)) divisor width =
      (value / divisor, value % divisor) := by
  have answer := binary_division_exact (fun position => value.testBit (width - 1 - position)) divisor positive width
  dsimp only at answer
  rw [binary_input_encoded, Nat.mod_eq_of_lt fits] at answer
  exact Prod.ext answer.1 answer.2

theorem rational_binary_quotients (source : Fraction) (numerator denominator : Nat → Bool)
    (nwidth dwidth : Nat) (left : binary_input numerator nwidth = decode source.numerator.limbs)
    (right : binary_input denominator dwidth = source.denominator) :
    let factor := (reduce source).factor
    let n := binary_division numerator factor nwidth
    let d := binary_division denominator factor dwidth
    n.1 = decode (reduce source).fraction.numerator.limbs ∧ n.2 = 0 ∧
      d.1 = (reduce source).fraction.denominator ∧ d.2 = 0 := by
  let factor := (reduce source).factor
  have ⟨nq, nr⟩ := binary_division_exact numerator factor (reduce source).factor_positive nwidth
  have ⟨dq, dr⟩ := binary_division_exact denominator factor (reduce source).factor_positive dwidth
  dsimp only
  rw [nq, nr, dq, dr, left, right]
  exact ⟨(decode_encode _).symm, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left ..),
    rfl, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)⟩

def upper_word_bit (digit : UInt64) : Bool :=
  decide (2 ^ 63 ≤ digit.toNat)

theorem native_upper_word_bit (digit : UInt64) :
    (digit >>> 63).toNat = bit_value (upper_word_bit digit) := by
  have fits := digit.toNat_lt
  rw [UInt64.toNat_shiftRight]
  change digit.toNat >>> 63 = _
  rw [Nat.shiftRight_eq_div_pow]
  unfold upper_word_bit
  by_cases high : 2 ^ 63 ≤ digit.toNat
  · simp only [high, decide_true, bit_value, ite_true]
    omega
  · simp only [high, decide_false, bit_value, Bool.false_eq_true, ite_false]
    omega

private theorem low_word_exact (digit bit : Nat) (fits : digit < base) (small : bit ≤ 1) :
    (digit + digit + bit) % base + base * (if 2 ^ 63 ≤ digit then 1 else 0) =
      digit + digit + bit := by
  change digit < 18446744073709551616 at fits
  change (digit + digit + bit) % 18446744073709551616 +
    18446744073709551616 * (if 9223372036854775808 ≤ digit then 1 else 0) = _
  split <;> omega

def shifted_carry (remainder : Nat → UInt64) (incoming : Bool) : Nat → Bool
  | 0 => incoming
  | n + 1 => upper_word_bit (remainder n)

def shifted_word (remainder : Nat → UInt64) (incoming : Bool) (position : Nat) : UInt64 :=
  remainder position + remainder position + (if shifted_carry remainder incoming position then 1 else 0)

private theorem shifted_machine_word_exact (digit : UInt64) (incoming : Bool) :
    (digit + digit + (if incoming then 1 else 0)).toNat + base * bit_value (upper_word_bit digit) =
      digit.toNat + digit.toNat + bit_value incoming := by
  cases incoming with
  | false =>
    simpa [UInt64.toNat_add, bit_value, upper_word_bit, base] using
      low_word_exact digit.toNat 0 digit.toNat_lt (by decide)
  | true =>
    simpa [UInt64.toNat_add, bit_value, upper_word_bit, base] using
      low_word_exact digit.toNat 1 digit.toNat_lt (by decide)

theorem shifted_word_exact (remainder : Nat → UInt64) (incoming : Bool) (position : Nat) :
    (shifted_word remainder incoming position).toNat +
      base * bit_value (shifted_carry remainder incoming (position + 1)) =
      (remainder position).toNat + (remainder position).toNat + bit_value (shifted_carry remainder incoming position) :=
  shifted_machine_word_exact (remainder position) (shifted_carry remainder incoming position)

theorem shifting_exact (remainder : Nat → UInt64) (incoming : Bool) (width : Nat) :
    prefix_value (shifted_word remainder incoming) width + base ^ width * bit_value (shifted_carry remainder incoming width) =
      prefix_value remainder width + prefix_value remainder width + bit_value incoming := by
  induction width with
  | zero => simp [prefix_value, shifted_carry]
  | succ n ih =>
    have digit := shifted_word_exact remainder incoming n
    simp only [prefix_value, Nat.pow_succ]
    calc
      _ = prefix_value (shifted_word remainder incoming) n +
          base ^ n * ((shifted_word remainder incoming n).toNat +
            base * bit_value (shifted_carry remainder incoming (n + 1))) := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      _ = prefix_value (shifted_word remainder incoming) n +
          base ^ n * ((remainder n).toNat + (remainder n).toNat + bit_value (shifted_carry remainder incoming n)) := by rw [digit]
      _ = (prefix_value (shifted_word remainder incoming) n + base ^ n * bit_value (shifted_carry remainder incoming n)) +
          base ^ n * (remainder n).toNat + base ^ n * (remainder n).toNat := by
        rw [Nat.mul_add, Nat.mul_add]
        ac_rfl
      _ = _ := by rw [ih]; ac_rfl

def selected_difference (remainder divisor : Nat → UInt64) (incoming : Bool) (width : Nat) : Bool :=
  shifted_carry remainder incoming width || !(borrow_at (shifted_word remainder incoming) divisor width)

def restored_digit (remainder divisor : Nat → UInt64) (incoming : Bool) (width position : Nat) : UInt64 :=
  if selected_difference remainder divisor incoming width
  then difference_digit (shifted_word remainder incoming) divisor position
  else shifted_word remainder incoming position

private theorem chooses_remainder (limit divisor remainder limb difference : Nat)
    (top borrowed incoming : Bool) (divisor_fits : divisor < limit) (difference_fits : difference < limit)
    (reduced : remainder < divisor)
    (shifted : limb + limit * bit_value top = remainder + remainder + bit_value incoming)
    (subtracted : limb + limit * bit_value borrowed = divisor + difference) :
    let pick := top || !borrowed
    let output := if pick then difference else limb
    bit_value pick * divisor + output = remainder + remainder + bit_value incoming ∧ output < divisor := by
  cases top <;> cases borrowed <;> cases incoming <;> simp [bit_value] at * <;> omega

theorem native_restoring_step (remainder divisor : Nat → UInt64) (incoming : Bool) (width : Nat)
    (reduced : prefix_value remainder width < prefix_value divisor width) :
    let bit := selected_difference remainder divisor incoming width
    let output := prefix_value (restored_digit remainder divisor incoming width) width
    bit_value bit * prefix_value divisor width + output =
      prefix_value remainder width + prefix_value remainder width + bit_value incoming ∧
      output < prefix_value divisor width := by
  let shifted := shifted_word remainder incoming
  have chosen := chooses_remainder (base ^ width) (prefix_value divisor width) (prefix_value remainder width)
    (prefix_value shifted width) (prefix_value (difference_digit shifted divisor) width)
    (shifted_carry remainder incoming width) (borrow_at shifted divisor width) incoming
    (prefix_bound divisor width) (prefix_bound _ width) reduced
    (shifting_exact remainder incoming width) (borrow_scan shifted divisor width)
  have picked : (shifted_carry remainder incoming width || !(borrow_at shifted divisor width)) =
      selected_difference remainder divisor incoming width := rfl
  simp only [picked] at chosen
  cases bit : selected_difference remainder divisor incoming width with
  | false =>
    have words : restored_digit remainder divisor incoming width = shifted := by
      funext position
      simp [restored_digit, bit, shifted]
    simpa [words, bit] using chosen
  | true =>
    have words : restored_digit remainder divisor incoming width = difference_digit shifted divisor := by
      funext position
      simp [restored_digit, bit, shifted]
    simpa [words, bit] using chosen

private theorem restored_unique (divisor moved left right : Nat) (x y : Bool)
    (lx : bit_value x * divisor + left = moved)
    (ry : bit_value y * divisor + right = moved)
    (left_fits : left < divisor) (right_fits : right < divisor) :
    x = y ∧ left = right := by
  cases x <;> cases y <;> simp [bit_value] at * <;> omega

theorem native_restoring_matches (remainder divisor : Nat → UInt64) (incoming : Bool) (width : Nat)
    (reduced : prefix_value remainder width < prefix_value divisor width) :
    let reference := restoring_step (prefix_value divisor width) (prefix_value remainder width) incoming
    selected_difference remainder divisor incoming width = reference.1 ∧
      prefix_value (restored_digit remainder divisor incoming width) width = reference.2 := by
  have actual := native_restoring_step remainder divisor incoming width reduced
  have expected := restoring_step_exact (prefix_value divisor width) (prefix_value remainder width) incoming reduced
  simp only [Nat.mul_two] at expected
  exact restored_unique _ _ _ _ _ _ actual.1 expected.1 actual.2 expected.2

theorem native_admission (remainder divisor : Nat → UInt64) (width : Nat) (fits : width < base) :
    let order := Dispatch.descending remainder divisor 0 false width
    order.1 < base ∧ (order.2 = true ↔ prefix_value remainder width < prefix_value divisor width) :=
  ⟨Dispatch.scan_count_fits remainder divisor width 0 false (by simpa using fits),
    (Dispatch.native_order_prefix remainder divisor width).2⟩

theorem native_restoring_extent (remainder divisor : Nat → UInt64) (incoming : Bool) (width : Nat) :
    let digits := restored_digit remainder divisor incoming width
    (trims_quotient (fun position => digits (width - 1 - position)) width).2 =
      (encode (prefix_value digits width)).length := by
  dsimp only
  rw [(trims_canonically _ width).2, division_input_little_endian]

theorem cavity_remainder_read (remainder divisor : Nat → UInt64) (incoming : Bool) (width index : Nat)
    (entry : unified_cavity) :
    let kept := prefix_value (restored_digit remainder divisor incoming width) width
    let digit := read (encode kept) index
    let path := Glean.move entry.particle
      ⟨UInt32.ofNat digit.toNat, UInt32.ofNat (digit.toNat / 2 ^ 32), 0, 0⟩
    let output := path.fwd entry
    output.particle.w0.toNat + 2 ^ 32 * output.particle.w1.toNat =
      kept / base ^ index % base ∧ path.rev output = entry ∧
      (cavity_confined entry → cavity_confined output) :=
  cavity_limb_read (prefix_value (restored_digit remainder divisor incoming width) width) index entry

#print axioms restoring_step_exact
#print axioms binary_decomposes
#print axioms binary_division_exact
#print axioms binary_input_encoded
#print axioms divides_natural
#print axioms rational_binary_quotients
#print axioms native_upper_word_bit
#print axioms shifted_word_exact
#print axioms shifting_exact
#print axioms native_restoring_step
#print axioms native_restoring_matches
#print axioms native_admission
#print axioms native_restoring_extent
#print axioms cavity_remainder_read

end Glean.Quantum.Coeff
