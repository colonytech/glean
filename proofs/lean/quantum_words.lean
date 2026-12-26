namespace Glean.Quantum.Words

/-! the steps of examples/quantum.glean on numbers of many words, said of every word. a word is a number under the base,
2^64. a number is its words with the least first, and past its last word it is its sign. -/

def base : Nat := 2 ^ 64

/-- a sum is read back: with the sum of two words round the base and one of the two, the other is the sum less it -/
theorem sum_gives_back (a b : Nat) (ha : a < base) (hb : b < base) :
    ((a + b) % base + base - b) % base = a := by
  have h : base = 18446744073709551616 := rfl
  rw [h] at ha hb ⊢; omega

/-- what a word carries to the next is read off the sum: it is one where the sum came out under the word added -/
theorem carry_read_back (a b : Nat) (ha : a < base) (hb : b < base) :
    (a + b) / base = if (a + b) % base < b then 1 else 0 := by
  have h : base = 18446744073709551616 := rfl
  rw [h] at ha hb ⊢; split <;> omega

/-- three words and what the word below carried, which is at most two, carry at most two -/
theorem carry_of_four (u a b c : Nat) (hu : u < base) (ha : a < base) (hb : b < base) (hc : c ≤ 2) :
    (u + a + b + c) / base ≤ 2 := by
  have h : base = 18446744073709551616 := rfl
  rw [h] at hu ha hb ⊢; omega

/-- a word times an odd word is undone by the word that makes one with it: the product times that word is the word again -/
theorem inverse_undoes (q v u m : Nat) (one : q * v % m = 1 % m) : q * u % m * v % m = u % m := by
  rw [Nat.mod_mul_mod, Nat.mul_right_comm, Nat.mul_mod, one, ← Nat.mul_mod, Nat.one_mul]

/-- a word that undoes q under p undoes it under p times p after one step: x becomes x times two less q x -/
theorem newton_doubles (q x p : Int) (near : p ∣ q * x - 1) : p * p ∣ q * (x * (2 - q * x)) - 1 := by
  obtain ⟨t, ht⟩ := near
  refine ⟨-(t * t), ?_⟩
  have e : q * x = p * t + 1 := by omega
  have : q * (x * (2 - q * x)) = (q * x) * (2 - q * x) := by rw [Int.mul_assoc]
  rw [this, e]
  grind

/-- a number that takes one more word, the sign of the word under it, is the number it was. u is the number as its words
say it without a sign, and span is two to the bits of all its words -/
theorem sign_word_keeps (u span : Int) (under : Bool) :
    (u + (if under then 18446744073709551615 * span else 0)) - (if under then 18446744073709551616 * span else 0)
      = u - (if under then span else 0) := by
  cases under <;> simp <;> omega

/-- a quotient is whole where it fits. a number y within a bound, times a word q, that meets a number x within the same
bound round two words more than the bound, is q times y and no other: so x over q is y, and x is divided by q -/
theorem fits_is_whole (q x y bound k : Int) (hq0 : 0 < q) (hq : q < 9223372036854775808) (hb : 0 < bound)
    (hx1 : -bound ≤ x) (hx2 : x < bound) (hy1 : -bound ≤ y) (hy2 : y < bound)
    (round : q * y - x = 36893488147419103232 * (k * bound)) : q * y = x := by
  have a1 : q * y ≤ q * bound := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hy2) (Int.le_of_lt hq0)
  have a2 : q * (-bound) ≤ q * y := Int.mul_le_mul_of_nonneg_left hy1 (Int.le_of_lt hq0)
  have a3 : q * bound ≤ 9223372036854775807 * bound := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hb)
  have a4 : q * (-bound) = -(q * bound) := Int.mul_neg q bound
  by_cases k0 : k = 0
  · subst k0; simp at round; omega
  · exfalso
    rcases Int.lt_or_gt_of_ne k0 with neg | pos
    · have : k * bound ≤ -1 * bound := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hb)
      omega
    · have : 1 * bound ≤ k * bound := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hb)
      omega

#print axioms sum_gives_back
#print axioms carry_read_back
#print axioms carry_of_four
#print axioms inverse_undoes
#print axioms newton_doubles
#print axioms sign_word_keeps
#print axioms fits_is_whole
end Glean.Quantum.Words
