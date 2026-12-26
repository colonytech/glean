import quantum_coeff

namespace Glean.Quantum.Coeff.Subtract

open NatLimbs

private theorem decode_fits (xs : List Nat) (bounded : ∀ x ∈ xs, x < base) :
    decode xs < base ^ xs.length := by
  induction xs with
  | nil => simp [decode]
  | cons x xs ih =>
    have bit := bounded x (by simp)
    have rest := ih (fun y mem => bounded y (List.mem_cons_of_mem x mem))
    have room := Nat.mul_le_mul_left base rest
    change base * (decode xs + 1) ≤ base * base ^ xs.length at room
    rw [Nat.mul_add, Nat.mul_one] at room
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (base ^ xs.length) base, decode]
    omega

theorem padded_prefix (x : Signed) (width : Nat) (fits : x.limbs.length ≤ width) :
    prefix_value (word x) width = decode x.limbs := by
  have size := decode_fits x.limbs x.normalized.1
  have cap := Nat.pow_le_pow_right base_positive fits
  have view : word x = read (encode (decode x.limbs)) := by
    unfold word
    rw [encode_decode _ x.normalized]
  rw [view, prefix_encoded, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le size cap)]

/-- the padded native scan visits the larger extent; the final borrow is clear on ordered inputs. -/
theorem padded_difference (x y : Signed) (ordered : decode y.limbs ≤ decode x.limbs) :
    let width := max x.limbs.length y.limbs.length
    borrow_at (word x) (word y) width = false ∧
    prefix_value (difference_digit (word x) (word y)) width = decode x.limbs - decode y.limbs := by
  dsimp only
  let width := max x.limbs.length y.limbs.length
  have hx := padded_prefix x width (Nat.le_max_left ..)
  have hy := padded_prefix y width (Nat.le_max_right ..)
  have order_view : prefix_value (word y) width ≤ prefix_value (word x) width := by rw [hx, hy]; exact ordered
  have last := (borrow_order (word x) (word y) width).mpr order_view
  have equation := borrow_scan (word x) (word y) width
  rw [last, hx, hy] at equation
  simp [bit_value] at equation
  refine ⟨last, ?_⟩
  change prefix_value (difference_digit (word x) (word y)) width = _
  omega

def top_extent (digits : Nat → UInt64) : Nat → Nat
  | 0 => 0
  | n + 1 => if digits n = 0 then top_extent digits n else n + 1

theorem top_bound (digits : Nat → UInt64) (width : Nat) : top_extent digits width ≤ width := by
  induction width with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [top_extent]
    split <;> omega

theorem top_word (digits : Nat → UInt64) (width : Nat) (pos : 0 < top_extent digits width) :
    digits (top_extent digits width - 1) ≠ 0 := by
  induction width with
  | zero => simp [top_extent] at pos
  | succ n ih =>
    by_cases zero : digits n = 0
    · simp only [top_extent, zero, ite_true] at pos ⊢
      exact ih pos
    · simp [top_extent, zero]

theorem top_preserves (digits : Nat → UInt64) (width : Nat) :
    prefix_value digits (top_extent digits width) = prefix_value digits width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    by_cases zero : digits n = 0
    · rw [top_extent, ite_eq_left zero, ih, prefix_value, zero]
      simp
    · rw [top_extent, ite_eq_right zero]

theorem top_gap_zero (digits : Nat → UInt64) (width position : Nat)
    (above : top_extent digits width ≤ position) (inside : position < width) :
    digits position = 0 := by
  induction width generalizing position with
  | zero => omega
  | succ n ih =>
    by_cases zero : digits n = 0
    · rw [top_extent, ite_eq_left zero] at above
      by_cases boundary : position = n
      · rwa [boundary]
      · exact ih position above (by omega)
    · rw [top_extent, ite_eq_right zero] at above
      omega

def word_list (digits : Nat → UInt64) : Nat → List Nat
  | 0 => []
  | n + 1 => word_list digits n ++ [(digits n).toNat]

@[simp] theorem word_list_length (digits : Nat → UInt64) (n : Nat) : (word_list digits n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word_list, ih]

private theorem decode_snoc (xs : List Nat) (x : Nat) :
    decode (xs ++ [x]) = decode xs + base ^ xs.length * x := by
  induction xs with
  | nil => simp [decode]
  | cons y ys ih =>
    simp only [List.cons_append, decode, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [← Nat.mul_assoc base (base ^ ys.length) x, Nat.mul_comm base (base ^ ys.length)]
    ac_rfl

theorem word_list_value (digits : Nat → UInt64) (n : Nat) :
    decode (word_list digits n) = prefix_value digits n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word_list, decode_snoc, word_list_length, ih, prefix_value]

theorem word_list_bounded (digits : Nat → UInt64) (n : Nat) :
    ∀ x ∈ word_list digits n, x < base := by
  induction n with
  | zero => simp [word_list]
  | succ n ih =>
    intro x hx
    rw [word_list, List.mem_append, List.mem_singleton] at hx
    rcases hx with low | rfl
    · exact ih x low
    · exact (digits n).toNat_lt

theorem top_normalizes (digits : Nat → UInt64) (width : Nat) :
    normalized (word_list digits (top_extent digits width)) := by
  have high := top_word digits width
  generalize hx : top_extent digits width = top at high ⊢
  cases top with
  | zero => exact normalized_empty
  | succ n =>
    refine ⟨word_list_bounded _ _, ?_⟩
    have nonzero : digits n ≠ 0 := by simpa using high (Nat.succ_pos n)
    change 0 < ((word_list digits n ++ [(digits n).toNat]).getLast?).getD 1
    simp
    exact Nat.pos_of_ne_zero (fun h => nonzero (UInt64.toNat_inj.mp (by simpa using h)))

def nonzero_tag (word : UInt64) : Nat := if word = 0 then 0 else 1

/-- the native high-to-low result observer first adds a possible top, then advances its nonzero count. -/
def descending (digits : Nat → UInt64) (seen top : Nat) : Nat → Nat × Nat
  | 0 => (seen, top)
  | n + 1 =>
    descending digits (seen + nonzero_tag (digits n))
      (top + (if seen = 0 ∧ digits n ≠ 0 then n + 1 else 0)) n

private theorem nonzero_seen (digits : Nat → UInt64) (width seen top : Nat) (positive : 0 < seen) :
    (descending digits seen top width).2 = top := by
  induction width generalizing seen top with
  | zero => rfl
  | succ n ih =>
    rw [descending, ite_eq_right (fun yes => (Nat.ne_of_gt positive) yes.1), Nat.add_zero]
    exact ih _ _ (Nat.lt_of_lt_of_le positive (Nat.le_add_right ..))

theorem descending_top (digits : Nat → UInt64) (width : Nat) :
    (descending digits 0 0 width).2 = top_extent digits width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    by_cases zero : digits n = 0
    · simpa [descending, top_extent, nonzero_tag, zero] using ih
    · simpa [descending, top_extent, nonzero_tag, zero] using
        (nonzero_seen digits n 1 (n + 1) (by decide))

theorem descending_seen_fits (digits : Nat → UInt64) (width seen top : Nat)
    (fits : seen + width < base) :
    (descending digits seen top width).1 < base := by
  induction width generalizing seen top with
  | zero => simpa [descending] using fits
  | succ n ih =>
    rw [descending]
    have tag : nonzero_tag (digits n) ≤ 1 := by
      unfold nonzero_tag
      split <;> decide
    apply ih
    omega

def retained_digits (x y : Signed) : List Nat :=
  let digits := difference_digit (word x) (word y)
  let width := max x.limbs.length y.limbs.length
  word_list digits (descending digits 0 0 width).2

theorem retained_exact (x y : Signed) (ordered : decode y.limbs ≤ decode x.limbs) :
    retained_digits x y = encode (decode x.limbs - decode y.limbs) := by
  unfold retained_digits
  simp only [descending_top]
  rw [← encode_decode _ (top_normalizes ..), word_list_value, top_preserves, (padded_difference x y ordered).2]

theorem cancellation_is_empty (x : Signed) : retained_digits x x = [] := by
  rw [retained_exact x x (Nat.le_refl _), Nat.sub_self, encode_zero]

private theorem subtract_one_differs (x : UInt64) : x - 1 ≠ x := by
  intro eq
  have h := congrArg UInt64.toNat eq
  change (x - 1).toNat = x.toNat at h
  rw [UInt64.toNat_sub] at h
  have bounds := x.toNat_lt
  simp only [UInt64.reduceToNat] at h
  omega

/-- resetting the old bit by rereading the fresh output leaves the new native bit. -/
theorem native_word_step (a b : UInt64) (incoming : Bool) :
    let t := a - b
    let r := t - (if incoming then 1 else 0)
    decide (r ≠ t) = incoming ∧
    (decide (a < b) || (decide (t = 0) && decide (r ≠ t))) =
      (subtract_word a b incoming).2 := by
  cases incoming
  · simp [subtract_word]
  · have diff := subtract_one_differs (a - b)
    have small : a - b < 1 ↔ a - b = 0 := by
      rw [UInt64.lt_iff_toNat_lt]
      change (a - b).toNat < 1 ↔ a - b = 0
      rw [Nat.lt_one_iff]
      change (a - b).toNat = (0 : UInt64).toNat ↔ a - b = 0
      exact UInt64.toNat_inj
    simp [subtract_word, diff, small]

#print axioms padded_prefix
#print axioms padded_difference
#print axioms top_word
#print axioms top_preserves
#print axioms top_gap_zero
#print axioms top_normalizes
#print axioms descending_top
#print axioms descending_seen_fits
#print axioms retained_exact
#print axioms cancellation_is_empty
#print axioms native_word_step

end Glean.Quantum.Coeff.Subtract
