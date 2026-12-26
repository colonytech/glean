import quantum_product

namespace Glean.Quantum.WideProduct.Scan

open NatLimbs Coeff

/-- the old word and both carry tests are again readable after the write. -/
theorem recover_local (old word : UInt64) (incoming : Bool) :
    let bit : UInt64 := if incoming then 1 else 0
    let mid := old + word
    let end_ := mid + bit
    (end_ - bit) - word = old ∧
      decide (end_ - bit < (end_ - bit) - word ∨ end_ < end_ - bit) = (add_word old word incoming).2 := by
  simp [add_word]

theorem carry_clears (old addend : Nat → UInt64) (width : Nat)
    (fits : prefix_value old width + prefix_value addend width < base ^ width) :
    carry_at old addend width = false ∧ prefix_value (sum_digit old addend) width =
      prefix_value old width + prefix_value addend width := by
  have exact_add := carry_scan old addend width
  cases seen : carry_at old addend width
  · simp [seen, bit_value] at exact_add
    exact ⟨rfl, exact_add⟩
  · simp [seen, bit_value] at exact_add
    omega

def row_terms (left : UInt64) (position : Nat) : List UInt64 → List Nat
  | [] => []
  | right :: tail => left.toNat * right.toNat * base ^ position :: row_terms left (position + 1) tail

def pair_terms (right : List UInt64) (position : Nat) : List UInt64 → List Nat
  | [] => []
  | left :: tail => row_terms left position right ++ pair_terms right (position + 1) tail

theorem row_terms_value (left : UInt64) (position : Nat) (right : List UInt64) :
    (row_terms left position right).sum = left.toNat * word_value right * base ^ position := by
  induction right generalizing position with
  | nil => simp [row_terms, word_value, decode]
  | cons x xs ih =>
    rw [row_terms, List.sum_cons, ih, Nat.pow_succ]
    change left.toNat * x.toNat * base ^ position + left.toNat * word_value xs * (base ^ position * base) =
      left.toNat * (x.toNat + base * word_value xs) * base ^ position
    grind

theorem pair_terms_value (left right : List UInt64) (position : Nat) :
    (pair_terms right position left).sum = word_value left * word_value right * base ^ position := by
  induction left generalizing position with
  | nil => simp [pair_terms, word_value, decode]
  | cons x xs ih =>
    rw [pair_terms, List.sum_append, row_terms_value, ih, Nat.pow_succ]
    change x.toNat * word_value right * base ^ position + word_value xs * word_value right * (base ^ position * base) =
      (x.toNat + base * word_value xs) * word_value right * base ^ position
    grind

theorem word_value_bound (digits : List UInt64) : word_value digits < base ^ digits.length := by
  induction digits with
  | nil => simp [word_value, decode]
  | cons x xs ih =>
    have digit : x.toNat < base := x.toNat_lt
    have room := Nat.mul_le_mul_left base ih
    change base * (word_value xs + 1) ≤ base * base ^ xs.length at room
    rw [Nat.mul_add, Nat.mul_one] at room
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (base ^ xs.length) base]
    change x.toNat + base * word_value xs < base * base ^ xs.length
    omega

theorem product_room (left right : List UInt64) :
    word_value left * word_value right < base ^ (left.length + right.length) := by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (word_value_bound left) (word_value_bound right)

theorem partial_room (left right : List UInt64) (cut : Nat) :
    ((pair_terms right 0 left).take cut).sum < base ^ (left.length + right.length) := by
  let terms := pair_terms right 0 left
  have decomposed := congrArg List.sum (List.take_append_drop cut terms)
  rw [List.sum_append] at decomposed
  have rests : (terms.take cut).sum ≤ terms.sum := by omega
  have total : terms.sum = word_value left * word_value right := by
    dsimp [terms]
    rw [pair_terms_value, Nat.pow_zero, Nat.mul_one]
  rw [total] at rests
  exact Nat.lt_of_le_of_lt rests (product_room left right)

theorem positions_fit (left right i j : Nat) (hi : i < left) (hj : j < right) :
    i + j + 1 < left + right := by omega

theorem checked_extent (left right : UInt64) (fits : left ≤ left + right) :
    (left + right).toNat = left.toNat + right.toNat := by
  have not_wrapped := UInt64.not_lt.mpr fits
  simpa [carry_word, not_wrapped] using carry_word_exact left right

#print axioms checked_extent
#print axioms recover_local
#print axioms carry_clears
#print axioms row_terms_value
#print axioms pair_terms_value
#print axioms word_value_bound
#print axioms product_room
#print axioms partial_room
#print axioms positions_fit

end Glean.Quantum.WideProduct.Scan
