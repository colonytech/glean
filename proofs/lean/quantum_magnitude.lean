import quantum_coeff

namespace Glean.Quantum.Coeff

open NatLimbs leanonme.cavity_core

def span (left right : Signed) : Nat :=
  max left.limbs.length right.limbs.length

def terminal (left right : Signed) : Bool :=
  carry_at (word left) (word right) (span left right)

def retained_extent (left right : Signed) : Nat :=
  span left right + bit_value (terminal left right)

def magnitude_word (left right : Signed) (i : Nat) : UInt64 :=
  if i < span left right then sum_digit (word left) (word right) i
  else if i = span left right then (if terminal left right then 1 else 0) else 0

theorem magnitude_below (digits : List Nat) (valid : NatLimbs.normalized digits) :
    decode digits < base ^ digits.length := by
  induction digits with
  | nil => simp [decode]
  | cons digit rest ih =>
    have first := valid.1 digit (List.mem_cons.mpr (Or.inl rfl))
    have tail := ih (normalized_tail digit rest valid)
    have bound := Nat.mul_le_mul_left base tail
    change base * (decode rest + 1) ≤ base * base ^ rest.length at bound
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm base (base ^ rest.length)] at bound
    simp only [List.length_cons, Nat.pow_succ, decode]
    omega

theorem magnitude_floor (digits : List Nat) (valid : NatLimbs.normalized digits) (nonempty : digits ≠ []) :
    base ^ (digits.length - 1) ≤ decode digits := by
  induction digits with
  | nil => exact (nonempty rfl).elim
  | cons digit rest ih =>
    cases rest with
    | nil =>
      have positive := positive_decode [digit] valid (by simp)
      simpa [decode] using (Nat.succ_le_of_lt positive)
    | cons next remaining =>
      have tail_valid := normalized_tail digit (next :: remaining) valid
      have tail := ih tail_valid (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at tail ⊢
      simp only [decode, Nat.pow_succ]
      calc
        base ^ remaining.length * base = base * base ^ remaining.length := Nat.mul_comm ..
        _ ≤ base * decode (next :: remaining) := Nat.mul_le_mul_left _ tail
        _ ≤ digit + base * decode (next :: remaining) := Nat.le_add_left ..

theorem magnitude_prefix (x : Signed) (width : Nat) (fits : x.limbs.length ≤ width) :
    prefix_value (word x) width = decode x.limbs := by
  have below := magnitude_below x.limbs x.normalized
  have extent := Nat.pow_le_pow_right base_positive fits
  unfold word
  rw [← encode_decode x.limbs x.normalized, prefix_encoded, decode_encode]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le below extent)

theorem retained_scan (left right : Signed) :
    prefix_value (sum_digit (word left) (word right)) (span left right) +
      base ^ span left right * bit_value (terminal left right) = decode left.limbs + decode right.limbs := by
  unfold terminal
  rw [carry_scan, magnitude_prefix left (span left right) (Nat.le_max_left ..),
    magnitude_prefix right (span left right) (Nat.le_max_right ..)]

theorem terminal_exact (left right : Signed) :
    terminal left right = true ↔ base ^ span left right ≤ decode left.limbs + decode right.limbs := by
  unfold terminal
  rw [carry_overflow, magnitude_prefix left (span left right) (Nat.le_max_left ..),
    magnitude_prefix right (span left right) (Nat.le_max_right ..)]

private theorem lower_at_span (left right : Signed) (positive : 0 < span left right) :
    base ^ (span left right - 1) ≤ decode left.limbs + decode right.limbs := by
  unfold span at *
  by_cases order : left.limbs.length ≤ right.limbs.length
  · rw [Nat.max_eq_right order] at positive ⊢
    have present : right.limbs ≠ [] := by
      intro empty
      simp [empty] at positive
    exact Nat.le_trans (magnitude_floor _ right.normalized present) (Nat.le_add_left ..)
  · rw [Nat.max_eq_left (Nat.le_of_not_ge order)] at positive ⊢
    have present : left.limbs ≠ [] := by
      intro empty
      simp [empty] at positive
    exact Nat.le_trans (magnitude_floor _ left.normalized present) (Nat.le_add_right ..)

private theorem length_range (value width : Nat) (positive : 0 < width)
    (floor : base ^ (width - 1) ≤ value) (ceiling : value < base ^ width) :
    (encode value).length = width := by
  have valid := encode_normalized value
  have low := magnitude_below (encode value) valid
  rw [decode_encode] at low
  have power : 0 < base ^ (width - 1) := Nat.pow_pos base_positive
  have value_positive := Nat.lt_of_lt_of_le power floor
  have high := magnitude_floor (encode value) valid (encode_nonempty value_positive)
  rw [decode_encode] at high
  by_cases same : (encode value).length = width
  · exact same
  have order : (encode value).length < width ∨ width < (encode value).length := by omega
  rcases order with short | long
  · have limit := Nat.pow_le_pow_right base_positive (show (encode value).length ≤ width - 1 by omega)
    omega
  · have limit := Nat.pow_le_pow_right base_positive (show width ≤ (encode value).length - 1 by omega)
    omega

theorem normalized_extent (left right : Signed) :
    (encode (decode left.limbs + decode right.limbs)).length = retained_extent left right := by
  let width := span left right
  let total := decode left.limbs + decode right.limbs
  change (encode total).length = width + bit_value (terminal left right)
  by_cases empty : width = 0
  · have l : left.limbs.length ≤ width := Nat.le_max_left ..
    have r : right.limbs.length ≤ width := Nat.le_max_right ..
    rw [empty] at l r
    have lnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)
    have rnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero r)
    have c : terminal left right = false := by
      unfold terminal
      rw [show span left right = 0 from empty]
      rfl
    simp [total, empty, lnil, rnil, decode, c, bit_value]
  · have positive : 0 < width := Nat.pos_of_ne_zero empty
    cases bit : terminal left right with
    | false =>
      have below : total < base ^ width := by
        apply Nat.lt_of_not_ge
        intro at_least
        have actual := (terminal_exact left right).mpr at_least
        rw [bit] at actual
        contradiction
      simp only [bit_value, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact length_range total width positive (lower_at_span left right positive) below
    | true =>
      have above : base ^ width ≤ total := (terminal_exact left right).mp bit
      have left_limit := Nat.lt_of_lt_of_le (magnitude_below left.limbs left.normalized)
        (Nat.pow_le_pow_right base_positive (show left.limbs.length ≤ width from Nat.le_max_left ..))
      have right_limit := Nat.lt_of_lt_of_le (magnitude_below right.limbs right.normalized)
        (Nat.pow_le_pow_right base_positive (show right.limbs.length ≤ width from Nat.le_max_right ..))
      have room := Nat.mul_le_mul_left (base ^ width) base_multiple
      have below : total < base ^ (width + 1) := by
        unfold total
        rw [Nat.pow_succ]
        have split : base ^ width * 2 = base ^ width + base ^ width := Nat.mul_two _
        change base ^ width * 2 ≤ base ^ width * base at room
        omega
      simp only [bit_value, ite_true]
      exact length_range total (width + 1) (by omega) (by simpa using above) below

theorem retained_value (left right : Signed) :
    prefix_value (magnitude_word left right) (span left right + 1) =
      decode left.limbs + decode right.limbs := by
  have pref : ∀ width, width ≤ span left right →
      prefix_value (magnitude_word left right) width = prefix_value (sum_digit (word left) (word right)) width := by
    intro width bound
    induction width with
    | zero => rfl
    | succ n ih =>
      have inside : n < span left right := Nat.lt_of_succ_le bound
      rw [prefix_value, prefix_value, ih (Nat.le_of_lt inside), magnitude_word, ite_eq_left inside]
  rw [prefix_value, pref _ (Nat.le_refl _), magnitude_word, ite_eq_right (Nat.lt_irrefl _),
    ite_eq_left rfl]
  cases bit : terminal left right <;> simpa [bit, bit_value] using retained_scan left right

theorem count_words (width : UInt64) (carry : Bool) :
    let low := width + (if carry then 1 else 0)
    let high := if low < width then 1 else 0
    low.toNat + base * high = width.toNat + bit_value carry := by
  simpa [add_word, bit_value] using add_word_exact width 0 carry

theorem carry_slot (width position : Nat) (admitted : width < base) (inside : position < width) :
    (UInt64.ofNat position + 1).toNat = position + 1 ∧
      position + 1 ≤ width ∧
      UInt64.ofNat position + 1 ≠ UInt64.ofNat position := by
  have bound : position < base := Nat.lt_trans inside admitted
  have successor : position + 1 < base := Nat.lt_of_le_of_lt inside admitted
  have next := native_tile_increment position bound
  rw [Nat.mod_eq_of_lt successor] at next
  refine ⟨next, inside, ?_⟩
  intro collision
  have same := congrArg UInt64.toNat collision
  rw [next, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show position < 2 ^ 64 from bound)] at same
  omega

theorem same_sign_magnitude (left right : Signed) (same : left.negative = right.negative) :
    (add left right).limbs = encode (decode left.limbs + decode right.limbs) ∧
      (add left right).negative = (if retained_extent left right = 0 then false else left.negative) := by
  unfold add
  rw [ite_eq_left same]
  refine ⟨rfl, ?_⟩
  have normalized := normalized_extent left right
  have zero : decode left.limbs + decode right.limbs = 0 ↔ retained_extent left right = 0 := by
    rw [← normalized, List.length_eq_zero_iff, encode_nil_iff]
  change (if decode left.limbs + decode right.limbs = 0 then false else left.negative) = _
  by_cases h : retained_extent left right = 0
  · simp [(zero.mpr h), h]
  · have nonzero : decode left.limbs + decode right.limbs ≠ 0 := fun eq => h (zero.mp eq)
    rw [ite_eq_right nonzero, ite_eq_right h]

theorem cavity_retained_value (left right : Signed) (entry : unified_cavity)
    (read_left : entry.light_accum = (decode left.limbs : Int)) :
    let rhs := from_parts false (decode right.limbs)
    let path := add_transition rhs
    (path.fwd entry).light_accum =
      (prefix_value (magnitude_word left right) (span left right + 1) : Int) ∧
      path.rev (path.fwd entry) = entry ∧
      path.fwd (path.rev entry) = entry ∧
      (cavity_confined entry → cavity_confined (path.fwd entry)) := by
  dsimp only
  refine ⟨?_, (add_transition _).h_left_inv entry, (add_transition _).h_right_inv entry,
    (add_transition _).h_preserves_confinement entry⟩
  change entry.light_accum + value (from_parts false (decode right.limbs)) = _
  rw [read_left, value_from_parts, retained_value]
  rfl

#print axioms retained_scan
#print axioms terminal_exact
#print axioms normalized_extent
#print axioms retained_value
#print axioms count_words
#print axioms carry_slot
#print axioms same_sign_magnitude
#print axioms cavity_retained_value

end Glean.Quantum.Coeff
