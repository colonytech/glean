import quantum_index_scan
import Init.Data.Nat.Coprime

namespace Glean.Quantum.Coeff

open NatLimbs leanonme.cavity_core

/-- the q.index digits are data. zero has no stored digits and has a clear sign. -/
structure Signed where
  negative : Bool
  limbs : List Nat
  normalized : NatLimbs.normalized limbs
  zero_sign : limbs = [] → negative = false

theorem signed_ext {x y : Signed}
    (sign : x.negative = y.negative) (digits : x.limbs = y.limbs) : x = y := by
  cases x
  cases y
  cases sign
  cases digits
  rfl

def from_parts (negative : Bool) (magnitude : Nat) : Signed :=
  ⟨if magnitude = 0 then false else negative, encode magnitude, encode_normalized magnitude,
    fun empty => ite_eq_left ((encode_nil_iff _).mp empty)⟩

def value (x : Signed) : Int :=
  if x.negative then -(decode x.limbs : Int) else decode x.limbs

def pack (value : Int) : Signed :=
  from_parts (decide (value < 0)) value.natAbs

theorem value_from_parts (negative : Bool) (magnitude : Nat) :
    value (from_parts negative magnitude) = if negative then -(magnitude : Int) else magnitude := by
  by_cases h : magnitude = 0
  · subst magnitude
    cases negative <;> simp [value, from_parts, decode]
  · simp [value, from_parts, h, decode_encode]

theorem value_pack (z : Int) : value (pack z) = z := by
  cases z with
  | ofNat n =>
    have nonnegative : ¬ (n : Int) < 0 := by omega
    simp [pack, value_from_parts, nonnegative]
  | negSucc n =>
    have negative : Int.negSucc n < 0 := by omega
    rw [pack, decide_eq_true negative, value_from_parts]
    rfl

theorem pack_value (x : Signed) : pack (value x) = x := by
  cases h : x.negative with
  | false =>
    apply signed_ext
    · simp [pack, value, h, from_parts]
    · simp [pack, value, h, from_parts, encode_decode _ x.normalized]
  | true =>
    have nonempty : x.limbs ≠ [] := by
      intro empty
      have conflict := x.zero_sign empty
      rw [h] at conflict
      contradiction
    have positive := positive_decode x.limbs x.normalized nonempty
    have nonzero : decode x.limbs ≠ 0 := Nat.ne_of_gt positive
    apply signed_ext
    · simp [pack, value, h, from_parts, nonzero, positive]
    · simp [pack, value, h, from_parts, encode_decode _ x.normalized]

theorem value_injective {x y : Signed} (h : value x = value y) : x = y := by
  rw [← pack_value x, ← pack_value y, h]

theorem signed_zero (x : Signed) :
    value x = 0 ↔ x.limbs = [] ∧ x.negative = false := by
  constructor
  · intro zero
    rw [← pack_value x, zero]
    simp [pack, from_parts]
  · rintro ⟨empty, sign⟩
    simp [value, empty, sign, decode]

def negate (x : Signed) : Signed :=
  if empty : x.limbs = [] then x
  else { x with negative := !x.negative, zero_sign := fun e => (empty e).elim }

theorem value_negate (x : Signed) : value (negate x) = -value x := by
  by_cases empty : x.limbs = []
  · simp [negate, empty, value, decode]
  · cases sign : x.negative <;> simp [negate, empty, value, sign]

theorem negate_return (x : Signed) : negate (negate x) = x := by
  apply value_injective
  simp only [value_negate, Int.neg_neg]

/-- operands of the signed combine stay separate. the digit pass chooses carry or borrow. -/
def add (x y : Signed) : Signed :=
  let a := decode x.limbs
  let b := decode y.limbs
  if x.negative = y.negative then from_parts x.negative (a + b)
  else if b ≤ a then from_parts x.negative (a - b)
  else from_parts y.negative (b - a)

theorem value_add (x y : Signed) : value (add x y) = value x + value y := by
  cases hx : x.negative <;> cases hy : y.negative <;>
    by_cases order : decode y.limbs ≤ decode x.limbs <;>
    simp only [add, hx, hy, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, order] <;>
    rw [value_from_parts] <;> simp [value, hx, hy] <;> omega

def subtract (x y : Signed) : Signed := add x (negate y)

theorem value_subtract (x y : Signed) : value (subtract x y) = value x - value y := by
  rw [subtract, value_add, value_negate, Int.sub_eq_add_neg]

theorem add_subtract (x y : Signed) : subtract (add x y) y = x := by
  apply value_injective
  rw [value_subtract, value_add, Int.add_sub_cancel]

theorem subtract_add (x y : Signed) : add (subtract x y) y = x := by
  apply value_injective
  rw [value_add, value_subtract, Int.sub_add_cancel]

theorem conjugate (a b c d : Signed) :
    (⟨value a, value b, value c, value d⟩ : Amp).conj =
    ⟨value a, value (negate d), value (negate c), value (negate b)⟩ := by
  simp [Amp.conj, value_negate]

/-- coefficients of one and square root two in twice the real part. -/
def real_parts (x : Amp) : Int × Int :=
  (2 * x.a, x.b - x.d)

/-- coefficients of one and square root two in twice the imaginary part. -/
def imaginary_parts (x : Amp) : Int × Int :=
  (2 * x.c, x.b + x.d)

theorem conjugate_parts (x : Amp) :
    real_parts x.conj = real_parts x ∧
      imaginary_parts x.conj = (-(imaginary_parts x).1, -(imaginary_parts x).2) := by
  cases x
  simp [Amp.conj, real_parts, imaginary_parts] <;> omega

def bit_value (bit : Bool) : Nat := if bit then 1 else 0

def add_word (a b : UInt64) (incoming : Bool) : UInt64 × Bool :=
  let t := a + b
  let out := t + (if incoming then 1 else 0)
  (out, decide (t < a ∨ out < t))

theorem add_word_exact (a b : UInt64) (incoming : Bool) :
    let out := add_word a b incoming
    out.1.toNat + base * bit_value out.2 = a.toNat + b.toNat + bit_value incoming := by
  have a_bound := a.toNat_lt
  have b_bound := b.toNat_lt
  cases incoming <;>
    simp [add_word, bit_value, UInt64.lt_iff_toNat_lt, base] <;> split <;> omega

def subtract_word (a b : UInt64) (incoming : Bool) : UInt64 × Bool :=
  let t := a - b
  let borrow : UInt64 := if incoming then 1 else 0
  (t - borrow, decide (a < b ∨ t < borrow))

theorem subtract_word_exact (a b : UInt64) (incoming : Bool) :
    let out := subtract_word a b incoming
    a.toNat + base * bit_value out.2 = b.toNat + bit_value incoming + out.1.toNat := by
  have a_bound := a.toNat_lt
  have b_bound := b.toNat_lt
  cases incoming <;>
    simp [subtract_word, bit_value, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, base] <;> split <;> omega

/-- little-endian value of a finite prefix of the existing q.index word reader. -/
def prefix_value (digits : Nat → UInt64) : Nat → Nat
  | 0 => 0
  | n + 1 => prefix_value digits n + base ^ n * (digits n).toNat

theorem prefix_encoded (value width : Nat) :
    prefix_value (read (encode value)) width = value % base ^ width := by
  induction width with
  | zero => rw [prefix_value, Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [prefix_value, ih, read_encoded, Nat.pow_succ, Nat.mod_mul]

def carry_at (x y : Nat → UInt64) : Nat → Bool
  | 0 => false
  | n + 1 => (add_word (x n) (y n) (carry_at x y n)).2

def sum_digit (x y : Nat → UInt64) (n : Nat) : UInt64 :=
  (add_word (x n) (y n) (carry_at x y n)).1

theorem carry_scan (x y : Nat → UInt64) (width : Nat) :
    prefix_value (sum_digit x y) width + base ^ width * bit_value (carry_at x y width) =
      prefix_value x width + prefix_value y width := by
  induction width with
  | zero => simp [prefix_value, carry_at, bit_value]
  | succ n ih =>
    have word :
        (sum_digit x y n).toNat + base * bit_value (carry_at x y (n + 1)) =
          (x n).toNat + (y n).toNat + bit_value (carry_at x y n) :=
      add_word_exact (x n) (y n) (carry_at x y n)
    simp only [prefix_value, Nat.pow_succ]
    calc
      _ = prefix_value (sum_digit x y) n +
          base ^ n * ((sum_digit x y n).toNat + base * bit_value (carry_at x y (n + 1))) := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      _ = prefix_value (sum_digit x y) n +
          base ^ n * ((x n).toNat + (y n).toNat + bit_value (carry_at x y n)) := by rw [word]
      _ = (prefix_value (sum_digit x y) n + base ^ n * bit_value (carry_at x y n)) +
          base ^ n * (x n).toNat + base ^ n * (y n).toNat := by
        rw [Nat.mul_add, Nat.mul_add]
        ac_rfl
      _ = _ := by rw [ih]; ac_rfl

def borrow_at (x y : Nat → UInt64) : Nat → Bool
  | 0 => false
  | n + 1 => (subtract_word (x n) (y n) (borrow_at x y n)).2

def difference_digit (x y : Nat → UInt64) (n : Nat) : UInt64 :=
  (subtract_word (x n) (y n) (borrow_at x y n)).1

theorem borrow_scan (x y : Nat → UInt64) (width : Nat) :
    prefix_value x width + base ^ width * bit_value (borrow_at x y width) =
      prefix_value y width + prefix_value (difference_digit x y) width := by
  induction width with
  | zero => simp [prefix_value, borrow_at, bit_value]
  | succ n ih =>
    have word :
        (x n).toNat + base * bit_value (borrow_at x y (n + 1)) =
          (y n).toNat + bit_value (borrow_at x y n) + (difference_digit x y n).toNat :=
      subtract_word_exact (x n) (y n) (borrow_at x y n)
    simp only [prefix_value, Nat.pow_succ]
    calc
      _ = prefix_value x n +
          base ^ n * ((x n).toNat + base * bit_value (borrow_at x y (n + 1))) := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      _ = prefix_value x n +
          base ^ n * ((y n).toNat + bit_value (borrow_at x y n) + (difference_digit x y n).toNat) := by
        rw [word]
      _ = (prefix_value x n + base ^ n * bit_value (borrow_at x y n)) +
          base ^ n * (y n).toNat + base ^ n * (difference_digit x y n).toNat := by
        rw [Nat.mul_add, Nat.mul_add]
        ac_rfl
      _ = _ := by rw [ih]; ac_rfl

theorem prefix_bound (digits : Nat → UInt64) (width : Nat) :
    prefix_value digits width < base ^ width := by
  induction width with
  | zero => simp [prefix_value]
  | succ n ih =>
    have fits : (digits n).toNat < base := (digits n).toNat_lt
    have room := Nat.mul_le_mul_left (base ^ n) fits
    change base ^ n * ((digits n).toNat + 1) ≤ base ^ n * base at room
    rw [Nat.mul_add, Nat.mul_one] at room
    rw [prefix_value, Nat.pow_succ]
    omega

theorem borrow_order (x y : Nat → UInt64) (width : Nat) :
    borrow_at x y width = false ↔ prefix_value y width ≤ prefix_value x width := by
  have exact_words := borrow_scan x y width
  have fits := prefix_bound (difference_digit x y) width
  cases last : borrow_at x y width <;>
    simp [last, bit_value] at exact_words ⊢ <;> omega

theorem carry_overflow (x y : Nat → UInt64) (width : Nat) :
    carry_at x y width = true ↔ base ^ width ≤ prefix_value x width + prefix_value y width := by
  have exact_words := carry_scan x y width
  have fits := prefix_bound (sum_digit x y) width
  cases last : carry_at x y width <;>
    simp [last, bit_value] at exact_words ⊢ <;> omega

theorem wide_boundary :
    let bound : Nat := base ^ 2
    let before := pack (bound - 1 : Nat)
    let one := pack 1
    let wider := add before one
    wider.limbs = [0, 0, 1] ∧
      (subtract wider one).limbs = [base - 1, base - 1] ∧
      (add wider (negate wider)).limbs = [] ∧
      (add wider (negate wider)).negative = false := by
  dsimp only
  have base_pos : 0 < base := base_positive
  have last_pos : 0 < base - 1 := Nat.sub_pos_of_lt base_multiple
  have last_fits : base - 1 < base := by omega
  have large := normalized_cons 0 [0, 1] base_positive (by simp)
    (normalized_cons 0 [1] base_positive (by simp)
      (normalized_single 1 (by decide) base_multiple))
  have lesser := normalized_cons (base - 1) [base - 1] last_fits (by simp)
    (normalized_single (base - 1) last_pos last_fits)
  have large_words := encode_decode [0, 0, 1] large
  have lesser_words := encode_decode [base - 1, base - 1] lesser
  have large_value : decode [0, 0, 1] = base ^ 2 := by decide
  have lesser_value : decode [base - 1, base - 1] = base ^ 2 - 1 := by decide
  rw [large_value] at large_words
  rw [lesser_value] at lesser_words
  have wider : add (pack ((base ^ 2 - 1 : Nat) : Int)) (pack 1) = pack ((base ^ 2 : Nat) : Int) := by
    apply value_injective
    rw [value_add, value_pack, value_pack, value_pack]
    have positive : 0 < base ^ 2 := Nat.pow_pos base_positive
    omega
  rw [add_subtract]
  refine ⟨?_, ?_, (signed_zero _).mp ?_⟩
  · rw [wider]
    exact large_words
  · exact lesser_words
  · rw [value_add, value_negate]
    omega

/-- lift an exact scalar add through the existing cavity accumulator. -/
def add_transition (rhs : Signed) : cavity_transition :=
  coupled_cavity_transition Glean.origin.particle Glean.origin.particle (value rhs) 0 0

theorem cavity_add (rhs : Signed) (entry : unified_cavity) :
    let step := add_transition rhs
    pack (step.fwd entry).light_accum = add (pack entry.light_accum) rhs ∧
    pack (step.rev entry).light_accum = subtract (pack entry.light_accum) rhs ∧
    step.rev (step.fwd entry) = entry ∧
    step.fwd (step.rev entry) = entry ∧
    (cavity_confined entry → cavity_confined (step.fwd entry)) := by
  dsimp only
  refine ⟨?_, ?_, (add_transition rhs).h_left_inv entry, (add_transition rhs).h_right_inv entry,
    (add_transition rhs).h_preserves_confinement entry⟩
  · apply value_injective
    rw [value_pack, value_add, value_pack]
    rfl
  · apply value_injective
    rw [value_pack, value_subtract, value_pack]
    rfl

#print axioms value_pack
#print axioms pack_value
#print axioms signed_zero
#print axioms value_negate
#print axioms negate_return
#print axioms value_add
#print axioms value_subtract
#print axioms add_subtract
#print axioms subtract_add
#print axioms conjugate
#print axioms conjugate_parts
#print axioms add_word_exact
#print axioms subtract_word_exact
#print axioms prefix_encoded
#print axioms carry_scan
#print axioms borrow_scan
#print axioms borrow_order
#print axioms carry_overflow
#print axioms wide_boundary
#print axioms cavity_add

end Glean.Quantum.Coeff

namespace Glean.Quantum.Coeff

open NatLimbs leanonme.cavity_core

def word (x : Signed) (position : Nat) : UInt64 :=
  read x.limbs position

def sign_word (x : Signed) : UInt64 :=
  if x.negative then 1 else 0

theorem missing_word (x : Signed) (position : Nat) (outside : x.limbs.length ≤ position) :
    word x position = 0 := by
  unfold word NatLimbs.read
  rw [List.getElem?_eq_none outside]
  rfl

/-- the nest swaps the lanes below their larger extent. untouched positions were zero. -/
def swap_word (left right : Signed) (position : Nat) : UInt64 :=
  if position < max left.limbs.length right.limbs.length then word right position
  else word left position

theorem swap_reads (left right : Signed) (position : Nat) :
    swap_word left right position = word right position := by
  unfold swap_word
  split
  · rfl
  · rename_i outside
    have maximum : max left.limbs.length right.limbs.length ≤ position := by omega
    rw [missing_word left position (Nat.le_trans (Nat.le_max_left ..) maximum),
      missing_word right position (Nat.le_trans (Nat.le_max_right ..) maximum)]

theorem scan_extent (left right : Signed) (hl : left.limbs.length < base)
    (hr : right.limbs.length < base) :
    let a := UInt64.ofNat left.limbs.length
    let b := UInt64.ofNat right.limbs.length
    (if a < b then b else a).toNat = max left.limbs.length right.limbs.length := by
  dsimp only
  have a_value : (UInt64.ofNat left.limbs.length).toNat = left.limbs.length :=
    by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show left.limbs.length < 2 ^ 64 from hl)]
  have b_value : (UInt64.ofNat right.limbs.length).toNat = right.limbs.length :=
    by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show right.limbs.length < 2 ^ 64 from hr)]
  split
  · rename_i order
    rw [UInt64.lt_iff_toNat_lt, a_value, b_value] at order
    rw [b_value, Nat.max_eq_right (Nat.le_of_lt order)]
  · rename_i order
    rw [UInt64.lt_iff_toNat_lt, a_value, b_value] at order
    rw [a_value, Nat.max_eq_left (Nat.le_of_not_gt order)]

theorem scan_word_bound (extent : UInt64) (tile : Nat) (ht : tile < 4) :
    let stride := UInt64.ofNat tile_stride
    let start := UInt64.ofNat tile * stride
    let left := if start < extent then extent - start else 0
    (if left < stride then left else stride).toNat = tile_length tile_stride extent.toNat tile := by
  dsimp only
  let stride := UInt64.ofNat tile_stride
  let start := UInt64.ofNat tile * stride
  have hs : start.toNat = tile * tile_stride := by
    simpa [start, stride] using native_tile_word tile 0 ht (by decide)
  have hw : stride.toNat = tile_stride := by decide
  let left := if start < extent then extent - start else 0
  have left_value : left.toNat = extent.toNat - tile * tile_stride := by
    unfold left
    split
    · rename_i inside
      have ha : start ≤ extent := UInt64.le_iff_toNat_le.mpr
        (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp inside))
      rw [UInt64.toNat_sub_of_le extent start ha, hs]
    · rename_i outside
      rw [UInt64.lt_iff_toNat_lt, hs] at outside
      exact (Nat.sub_eq_zero_of_le (Nat.le_of_not_gt outside)).symm
  change (if left < stride then left else stride).toNat = _
  unfold tile_length
  by_cases less : left < stride
  · rw [ite_eq_left less]
    rw [UInt64.lt_iff_toNat_lt, left_value, hw] at less
    rw [left_value, Nat.min_eq_right (Nat.le_of_lt less)]
  · rw [ite_eq_right less]
    rw [UInt64.lt_iff_toNat_lt, left_value, hw] at less
    rw [hw, Nat.min_eq_left (Nat.le_of_not_gt less)]

/-- a lane address is visited exactly once below that extent. -/
theorem scan_exact (extent position : Nat) (fits : extent ≤ base) :
    (∃ tile offset, tile < 4 ∧ offset < tile_length tile_stride extent tile ∧
      tile * tile_stride + offset = position) ↔ position < extent := by
  constructor
  · rintro ⟨tile, offset, _, range, rfl⟩
    exact ((position_in_tile ..).mp range).2
  · intro inside
    exact ⟨_, _, native_tiled_position extent position fits inside⟩

theorem scan_unique (extent tile offset : Nat) (inside : offset < tile_length tile_stride extent tile) :
    (tile * tile_stride + offset) / tile_stride = tile ∧
      (tile * tile_stride + offset) % tile_stride = offset := by
  exact tile_origin_unique _ _ _ (by decide) ((position_in_tile ..).mp inside).1

theorem negate_wire (x : Signed) :
    (negate x).limbs = x.limbs ∧
    (negate x).limbs.length = x.limbs.length ∧
    sign_word (negate x) = sign_word x ^^^ (if x.limbs.length = 0 then 0 else 1) := by
  by_cases empty : x.limbs = []
  · simp [negate, empty]
  · have nonempty : x.limbs.length ≠ 0 := fun zero => empty (List.length_eq_zero_iff.mp zero)
    cases sign : x.negative <;> simp [negate, empty, nonempty, sign_word, sign]

theorem conjugate_return (a b c d : Signed) :
    (a, negate (negate b), negate (negate c), negate (negate d)) = (a, b, c, d) := by
  simp only [negate_return]

/-- a moved word follows the same particle-cavity read as an ordinary q.index digit. -/
theorem cavity_swapped_word (left right : Signed) (position : Nat) (entry : unified_cavity) :
    ∃ path : cavity_transition,
      let out := (path.fwd entry).particle
      out.w0.toNat + 2 ^ 32 * out.w1.toNat = (swap_word left right position).toNat ∧
        path.rev (path.fwd entry) = entry ∧
        path.fwd (path.rev entry) = entry ∧
        (cavity_confined entry → cavity_confined (path.fwd entry)) := by
  let digit := read (encode (decode right.limbs)) position
  let carrier : Glean.Address := ⟨UInt32.ofNat digit.toNat, UInt32.ofNat (digit.toNat / 2 ^ 32), 0, 0⟩
  let path := Glean.move entry.particle carrier
  refine ⟨path, ?_, path.h_left_inv entry, path.h_right_inv entry, path.h_preserves_confinement entry⟩
  have built := (cavity_limb_read (decode right.limbs) position entry).1
  rw [← read_encoded (decode right.limbs) position] at built
  rw [swap_reads]
  have digit_ok : digit = word right position := by
    unfold digit word
    rw [encode_decode _ right.normalized]
  rw [← digit_ok]
  exact built

#print axioms missing_word
#print axioms swap_reads
#print axioms scan_extent
#print axioms scan_word_bound
#print axioms scan_exact
#print axioms scan_unique
#print axioms negate_wire
#print axioms conjugate_return
#print axioms cavity_swapped_word

end Glean.Quantum.Coeff

namespace Glean.Quantum.Coeff

open NatLimbs

structure Fraction where
  numerator : Signed
  denominator : Nat
  positive : 0 < denominator

structure RetainedReduction where
  fraction : Fraction
  factor : Nat
  factor_positive : 0 < factor
  reduced : Nat.Coprime (decode fraction.numerator.limbs) fraction.denominator

def reduce (source : Fraction) : RetainedReduction :=
  let numerator := decode source.numerator.limbs
  let divisor := numerator.gcd source.denominator
  let positive := Nat.gcd_pos_of_pos_right numerator source.positive
  { fraction :=
      { numerator := from_parts source.numerator.negative (numerator / divisor)
        denominator := source.denominator / divisor
        positive := Nat.div_gcd_pos_of_pos_right numerator source.positive }
    factor := divisor
    factor_positive := positive
    reduced := by
      change Nat.Coprime (decode (encode (numerator / divisor))) (source.denominator / divisor)
      rw [decode_encode]
      exact Nat.coprime_div_gcd_div_gcd positive }

def reconstruct (held : RetainedReduction) : Fraction :=
  { numerator := pack (value held.fraction.numerator * (held.factor : Int))
    denominator := held.fraction.denominator * held.factor
    positive := Nat.mul_pos held.fraction.positive held.factor_positive }

private theorem fraction_ext {x y : Fraction} (top : x.numerator = y.numerator)
    (bottom : x.denominator = y.denominator) : x = y := by
  cases x
  cases y
  cases top
  cases bottom
  rfl

theorem exact_reduction (source : Fraction) : reconstruct (reduce source) = source := by
  let numerator := decode source.numerator.limbs
  let divisor := numerator.gcd source.denominator
  have divide_numerator : numerator / divisor * divisor = numerator :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left numerator source.denominator)
  have divide_denominator : source.denominator / divisor * divisor = source.denominator :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right numerator source.denominator)
  apply fraction_ext
  · apply value_injective
    change value (pack (value (from_parts source.numerator.negative (numerator / divisor)) *
      (divisor : Int))) = value source.numerator
    rw [value_pack, value_from_parts]
    cases sign : source.numerator.negative <;>
      simp only [sign, Bool.false_eq_true, ite_false, ite_true, value, Int.neg_mul] <;>
      rw [← Int.natCast_mul, divide_numerator]
  · exact divide_denominator

theorem reduction_keeps_value (source : Fraction) :
    value source.numerator * ((reduce source).fraction.denominator : Int) =
      value (reduce source).fraction.numerator * (source.denominator : Int) := by
  let reduced := reduce source
  have numerator := congrArg (fun f : Fraction => value f.numerator) (exact_reduction source)
  have denominator := congrArg Fraction.denominator (exact_reduction source)
  change value (pack (value reduced.fraction.numerator * (reduced.factor : Int))) =
    value source.numerator at numerator
  change reduced.fraction.denominator * reduced.factor = source.denominator at denominator
  rw [value_pack] at numerator
  change value source.numerator * (reduced.fraction.denominator : Int) =
    value reduced.fraction.numerator * (source.denominator : Int)
  rw [← numerator, ← denominator, Int.natCast_mul]
  ac_rfl

private theorem magnitude_value (x : Signed) : (value x).natAbs = decode x.limbs := by
  cases sign : x.negative <;> simp [value, sign]

private theorem retained_ext {x y : RetainedReduction} (fraction : x.fraction = y.fraction)
    (factor : x.factor = y.factor) : x = y := by
  cases x
  cases y
  cases fraction
  cases factor
  rfl

theorem exact_reconstruction (held : RetainedReduction) : reduce (reconstruct held) = held := by
  have magnitude : decode (reconstruct held).numerator.limbs =
      decode held.fraction.numerator.limbs * held.factor := by
    change decode (encode (value held.fraction.numerator * (held.factor : Int)).natAbs) = _
    rw [decode_encode, Int.natAbs_mul, magnitude_value]
    rfl
  have factor : (reduce (reconstruct held)).factor = held.factor := by
    change Nat.gcd (decode (reconstruct held).numerator.limbs)
      (held.fraction.denominator * held.factor) = _
    rw [magnitude, Nat.gcd_mul_right, held.reduced.gcd_eq_one, Nat.one_mul]
  refine retained_ext (fraction_ext ?_ ?_) factor
  · apply value_injective
    have returned := congrArg (fun f : Fraction => value f.numerator)
      (exact_reduction (reconstruct held))
    change value (pack (value (reduce (reconstruct held)).fraction.numerator *
      ((reduce (reconstruct held)).factor : Int))) =
      value (pack (value held.fraction.numerator * (held.factor : Int))) at returned
    rw [value_pack, value_pack, factor] at returned
    have nonzero : (held.factor : Int) ≠ 0 := by
      have positive := held.factor_positive
      omega
    exact Int.eq_of_mul_eq_mul_right nonzero returned
  · have returned := congrArg Fraction.denominator (exact_reduction (reconstruct held))
    change (reduce (reconstruct held)).fraction.denominator * (reduce (reconstruct held)).factor =
      held.fraction.denominator * held.factor at returned
    rw [factor] at returned
    exact Nat.eq_of_mul_eq_mul_right held.factor_positive returned

#print axioms exact_reconstruction

private def wide_factor : Nat := 2 ^ 129

private def wide_source : Fraction :=
  ⟨pack (-(3 * (wide_factor : Int))), 5 * wide_factor, by decide⟩

theorem wide_reduction :
    let held := reduce wide_source
    value held.fraction.numerator = -3 ∧ held.fraction.denominator = 5 ∧
      held.factor = wide_factor ∧ decode (encode held.factor) = wide_factor := by
  have magnitude : decode wide_source.numerator.limbs = 3 * wide_factor := by
    change decode (encode ((-(3 * (wide_factor : Int))).natAbs)) = _
    rw [decode_encode]
    simp [Int.natAbs_mul]
  have sign : wide_source.numerator.negative = true := by decide
  have gcd : Nat.gcd (3 * wide_factor) (5 * wide_factor) = wide_factor := by
    rw [Nat.gcd_mul_right]
    decide
  let n := decode wide_source.numerator.limbs
  let d := n.gcd wide_source.denominator
  change value (from_parts wide_source.numerator.negative (n / d)) = -3 ∧
    wide_source.denominator / d = 5 ∧ d = wide_factor ∧ decode (encode d) = wide_factor
  have factor : d = wide_factor := by
    change Nat.gcd (decode wide_source.numerator.limbs) (5 * wide_factor) = wide_factor
    rw [magnitude]
    exact gcd
  have h : 0 < wide_factor := by decide
  rw [factor, value_from_parts, sign, decode_encode]
  change -((n / wide_factor : Nat) : Int) = -3 ∧ (5 * wide_factor) / wide_factor = 5 ∧
    wide_factor = wide_factor ∧ wide_factor = wide_factor
  have n_value : n = 3 * wide_factor := magnitude
  rw [n_value, Nat.mul_div_cancel _ h, Nat.mul_div_cancel _ h]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem retained_factor_read (held : RetainedReduction) (index : Nat)
    (entry : leanonme.cavity_core.unified_cavity) :
    let word := read (encode held.factor) index
    let path := Glean.move entry.particle
      ⟨UInt32.ofNat word.toNat, UInt32.ofNat (word.toNat / 2 ^ 32), 0, 0⟩
    let output := path.fwd entry
    output.particle.w0.toNat + 2 ^ 32 * output.particle.w1.toNat =
        held.factor / base ^ index % base ∧
      path.rev output = entry ∧
      (leanonme.cavity_core.cavity_confined entry → leanonme.cavity_core.cavity_confined output) :=
  cavity_limb_read held.factor index entry

#print axioms retained_factor_read
#print axioms exact_reduction
#print axioms reduction_keeps_value
#print axioms wide_reduction

end Glean.Quantum.Coeff
