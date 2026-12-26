import quantum_binary_division

namespace Glean.Quantum.Coeff

open NatLimbs leanonme.cavity_core

def row_capacity (bits width : Nat) : Prop :=
  0 < width ∧ width < base ∧ bits ≤ (base - 1 - (width - 1)) / width

theorem row_slot_fits (bits width row limb : Nat) (capacity : row_capacity bits width)
    (last : row ≤ bits) (inside : limb < width) : row * width + limb < base := by
  obtain ⟨positive, width_fits, fits⟩ := capacity
  have limit := (Nat.le_div_iff_mul_le positive).mp fits
  have rows := Nat.mul_le_mul_right width last
  have room := base_positive
  omega

theorem rows_disjoint (width row from_limb into_limb : Nat) (inside : from_limb < width) :
    row * width + from_limb < (row + 1) * width + into_limb := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem row_slot_word (bits width row limb : Nat) (capacity : row_capacity bits width)
    (last : row ≤ bits) (inside : limb < width) (row_fits : row < base) :
    (UInt64.ofNat row * UInt64.ofNat width + UInt64.ofNat limb).toNat = row * width + limb := by
  have slot := row_slot_fits bits width row limb capacity last inside
  have product := Nat.lt_of_le_of_lt (Nat.le_add_right (row * width) limb) slot
  have limb_fits := Nat.lt_trans inside capacity.2.1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show row < 2 ^ 64 from row_fits),
    Nat.mod_eq_of_lt (show width < 2 ^ 64 from capacity.2.1),
    Nat.mod_eq_of_lt (show limb < 2 ^ 64 from limb_fits),
    Nat.mod_eq_of_lt (show row * width < 2 ^ 64 from product),
    Nat.mod_eq_of_lt (show row * width + limb < 2 ^ 64 from slot)]

theorem driver_count_fits (words : Nat) (guard : words ≤ (base - 1) / 64) :
    words * 64 < base := by
  have fits := (Nat.le_div_iff_mul_le (show 0 < 64 by decide)).mp guard
  have positive := base_positive
  omega

theorem bit_coordinates (words position : Nat) (inside : position < words * 64) :
    let limb := words - 1 - position / 64
    let offset := 63 - position % 64
    limb < words ∧ offset < 64 ∧ 64 * limb + offset = words * 64 - 1 - position := by
  have pieces := Nat.mod_add_div position 64
  have offset := Nat.mod_lt position (show 0 < 64 by decide)
  have quotient := (Nat.div_lt_iff_lt_mul (show 0 < 64 by decide)).mpr inside
  dsimp only
  omega

private theorem test_bit_value (value position : Nat) :
    bit_value (value.testBit position) = (value >>> position) % 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have bound := Nat.mod_lt (value / 2 ^ position) (show 0 < 2 by decide)
  by_cases one : value / 2 ^ position % 2 = 1
  · simp [one, bit_value]
  · have zero : value / 2 ^ position % 2 = 0 := by omega
    simp [zero, bit_value]

theorem native_numerator_bit (value words position : Nat) (inside : position < words * 64) :
    let limb := words - 1 - position / 64
    let offset := 63 - position % 64
    (((read (encode value) limb) >>> UInt64.ofNat offset) % 2).toNat =
      bit_value (value.testBit (words * 64 - 1 - position)) := by
  let limb := words - 1 - position / 64
  let offset := 63 - position % 64
  have path := bit_coordinates words position inside
  have offset_fits : offset < 64 := path.2.1
  have repr_fits : offset < 2 ^ 64 := Nat.lt_trans offset_fits (by decide)
  have high : base ^ limb = 2 ^ (64 * limb) := (Nat.pow_mul 2 64 limb).symm
  have raw : (value / base ^ limb % base).testBit offset =
      value.testBit (words * 64 - 1 - position) := by
    rw [high, ← Nat.shiftRight_eq_div_pow]
    change (value >>> (64 * limb) % 2 ^ 64).testBit offset = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true offset_fits, Bool.true_and, Nat.testBit_shiftRight, path.2.2]
  dsimp only
  rw [UInt64.toNat_mod, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt repr_fits, Nat.mod_eq_of_lt offset_fits, read_encoded]
  change ((value / base ^ limb % base) >>> offset) % 2 = _
  rw [← test_bit_value (value / base ^ limb % base) offset, raw]

def quotient_bit_at (bits : Nat → Bool) (divisor position : Nat) : Bool :=
  (restoring_step divisor (binary_division bits divisor position).2 (bits position)).1

theorem quotient_bit_stream (bits : Nat → Bool) (divisor width : Nat) :
    binary_input (quotient_bit_at bits divisor) width = (binary_division bits divisor width).1 := by
  induction width with
  | zero => rfl
  | succ n ih => rw [binary_input, ih, binary_division, quotient_bit_at]

private theorem binary_input_bound (bits : Nat → Bool) (width : Nat) :
    binary_input bits width < 2 ^ width := by
  induction width with
  | zero => change 0 < 1; decide
  | succ n ih =>
    have bit : bit_value (bits n) ≤ 1 := by cases bits n <;> decide
    rw [binary_input, Nat.pow_succ]
    omega

theorem binary_concat (bits : Nat → Bool) (start length : Nat) :
    binary_input bits (start + length) =
      binary_input bits start * 2 ^ length + binary_input (fun p => bits (start + p)) length := by
  induction length with
  | zero => simp [binary_input]
  | succ n ih =>
    rw [← Nat.add_assoc, binary_input, ih, binary_input, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

def packed_prefix (bits : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => packed_prefix bits start n + bit_value (bits (start + n)) * 2 ^ (63 - n)

theorem packed_prefix_exact (bits : Nat → Bool) (start length : Nat) (fits : length ≤ 64) :
    packed_prefix bits start length =
      binary_input (fun i => bits (start + i)) length * 2 ^ (64 - length) := by
  induction length with
  | zero => simp [packed_prefix, binary_input]
  | succ n ih =>
    have prefix_fits : n ≤ 64 := Nat.le_trans (Nat.le_succ n) fits
    have same : 63 - n = 64 - (n + 1) := by omega
    have higher : 64 - n = 64 - (n + 1) + 1 := by omega
    rw [packed_prefix, ih prefix_fits, higher, same, binary_input, Nat.pow_succ, Nat.add_mul]
    ac_rfl

theorem packed_prefix_fits (bits : Nat → Bool) (start length : Nat) (fits : length ≤ 64) :
    packed_prefix bits start length < base := by
  have before := binary_input_bound (fun i => bits (start + i)) length
  have scaled := Nat.mul_lt_mul_of_pos_right before (Nat.pow_pos (show 0 < 2 by decide))
      (k := 2 ^ (64 - length))
  rw [← Nat.pow_add] at scaled
  have width : length + (64 - length) = 64 := by omega
  rw [width] at scaled
  rw [packed_prefix_exact bits start length fits]
  exact scaled

theorem shifted_bit_weight (bit : Bool) (offset : Nat) (fits : offset < 64) :
    (((if bit then 1 else 0 : UInt64) <<< UInt64.ofNat offset)).toNat =
      bit_value bit * 2 ^ offset := by
  have width : offset < 2 ^ 64 := Nat.lt_trans fits (by decide)
  have shift : (UInt64.ofNat offset).toNat % 64 = offset := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt width, Nat.mod_eq_of_lt fits]
  rw [UInt64.toNat_shiftLeft, shift, Nat.shiftLeft_eq]
  cases bit with
  | false => simp [bit_value]
  | true =>
    have power := Nat.pow_lt_pow_right (show 1 < 2 by decide) fits
    simp [bit_value, Nat.mod_eq_of_lt power]

theorem native_pack_step (bits : Nat → Bool) (start position : Nat) (inside : position < 64) :
    (UInt64.ofNat (packed_prefix bits start position) +
      ((if bits (start + position) then 1 else 0 : UInt64) <<< UInt64.ofNat (63 - position))).toNat =
      packed_prefix bits start (position + 1) := by
  have before := packed_prefix_fits bits start position (Nat.le_of_lt inside)
  have after := packed_prefix_fits bits start (position + 1) inside
  have offset : 63 - position < 64 := by omega
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show packed_prefix bits start position < 2 ^ 64 from before),
    shifted_bit_weight _ _ offset, ← packed_prefix, Nat.mod_eq_of_lt (show packed_prefix bits start (position + 1) < 2 ^ 64 from after)]

def packed_block (bits : Nat → Bool) (word : Nat) : UInt64 :=
  UInt64.ofNat (packed_prefix bits (word * 64) 64)

theorem packed_blocks_read (bits : Nat → Bool) (words : Nat) :
    division_input (packed_block bits) words = binary_input bits (words * 64) := by
  induction words with
  | zero => rfl
  | succ n ih =>
    have word := packed_prefix_fits bits (n * 64) 64 (Nat.le_refl _)
    rw [division_input, ih, packed_block, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show packed_prefix bits (n * 64) 64 < 2 ^ 64 from word),
      packed_prefix_exact _ _ _ (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.mul_one,
      Nat.add_mul, Nat.one_mul, binary_concat]
    rfl

theorem saved_row_refines (bits : Nat → Bool) (divisor_value position extent : Nat)
    (divisor current : Nat → UInt64) (positive : 0 < divisor_value)
    (factor : prefix_value divisor extent = divisor_value)
    (previous : prefix_value current extent = (binary_division bits divisor_value position).2) :
    selected_difference current divisor (bits position) extent = quotient_bit_at bits divisor_value position ∧
    prefix_value (restored_digit current divisor (bits position) extent) extent =
      (binary_division bits divisor_value (position + 1)).2 := by
  have fits := (binary_decomposes bits divisor_value positive position).2
  have valid : prefix_value current extent < prefix_value divisor extent := by
    rw [factor, previous]
    exact fits
  have exact := native_restoring_matches current divisor (bits position) extent valid
  rw [factor, previous] at exact
  exact exact

def saved_rows (bits : Nat → Bool) (divisor : Nat → UInt64) (extent : Nat) : Nat → Nat → UInt64
  | 0 => fun _ => 0
  | position + 1 =>
    restored_digit (saved_rows bits divisor extent position) divisor (bits position) extent

private theorem zero_prefix (extent : Nat) : prefix_value (fun _ => 0) extent = 0 := by
  induction extent with
  | zero => rfl
  | succ n ih => simp [prefix_value, ih]

theorem saved_rows_refine (bits : Nat → Bool) (divisor : Nat → UInt64) (extent position : Nat)
    (positive : 0 < prefix_value divisor extent) :
    prefix_value (saved_rows bits divisor extent position) extent =
      (binary_division bits (prefix_value divisor extent) position).2 := by
  induction position with
  | zero => exact zero_prefix extent
  | succ n ih =>
    exact (saved_row_refines bits (prefix_value divisor extent) n extent divisor
      (saved_rows bits divisor extent n) positive rfl ih).2

theorem saved_row_bit (bits : Nat → Bool) (divisor : Nat → UInt64) (extent position : Nat)
    (positive : 0 < prefix_value divisor extent) :
    selected_difference (saved_rows bits divisor extent position) divisor (bits position) extent =
      quotient_bit_at bits (prefix_value divisor extent) position :=
  (saved_row_refines bits (prefix_value divisor extent) position extent divisor
    (saved_rows bits divisor extent position) positive rfl (saved_rows_refine bits divisor extent position positive)).1

theorem driver_outputs (value divisor words : Nat) (positive : 0 < divisor) (fits : value < 2 ^ (words * 64)) :
    let bits := fun position => value.testBit (words * 64 - 1 - position)
    division_input (packed_block (quotient_bit_at bits divisor)) words = value / divisor ∧
      (binary_division bits divisor (words * 64)).2 = value % divisor := by
  let bits := fun position => value.testBit (words * 64 - 1 - position)
  have exact := divides_natural value divisor (words * 64) positive fits
  refine ⟨?_, congrArg Prod.snd exact⟩
  change division_input (packed_block (quotient_bit_at bits divisor)) words = _
  rw [packed_blocks_read, quotient_bit_stream]
  exact congrArg Prod.fst exact

theorem quotient_extent_driver (bits : Nat → Bool) (divisor words : Nat) :
    (trims_quotient (packed_block (quotient_bit_at bits divisor)) words).2 =
      (encode (binary_division bits divisor (words * 64)).1).length := by
  rw [(trims_canonically _ words).2, packed_blocks_read, quotient_bit_stream]

theorem remainder_extent_driver (bits : Nat → Bool) (divisor : Nat → UInt64) (extent position : Nat)
    (positive : 0 < prefix_value divisor extent) :
    (trims_quotient (fun i => saved_rows bits divisor extent position (extent - 1 - i)) extent).2 =
      (encode (binary_division bits (prefix_value divisor extent) position).2).length := by
  rw [(trims_canonically _ extent).2, division_input_little_endian, saved_rows_refine _ _ _ _ positive]

theorem cavity_driver_quotient (bits : Nat → Bool) (divisor words index : Nat) (entry : unified_cavity) :
    let amount := division_input (packed_block (quotient_bit_at bits divisor)) words
    let word := read (encode amount) index
    let path := Glean.move entry.particle
      ⟨UInt32.ofNat word.toNat, UInt32.ofNat (word.toNat / 2 ^ 32), 0, 0⟩
    let output := path.fwd entry
    output.particle.w0.toNat + 2 ^ 32 * output.particle.w1.toNat = amount / base ^ index % base ∧
      path.rev output = entry ∧ (cavity_confined entry → cavity_confined output) :=
  cavity_limb_read _ index entry

#print axioms row_slot_fits
#print axioms rows_disjoint
#print axioms row_slot_word
#print axioms driver_count_fits
#print axioms bit_coordinates
#print axioms native_numerator_bit
#print axioms quotient_bit_stream
#print axioms native_pack_step
#print axioms packed_blocks_read
#print axioms saved_row_refines
#print axioms saved_rows_refine
#print axioms saved_row_bit
#print axioms driver_outputs
#print axioms quotient_extent_driver
#print axioms remainder_extent_driver
#print axioms cavity_driver_quotient

end Glean.Quantum.Coeff
