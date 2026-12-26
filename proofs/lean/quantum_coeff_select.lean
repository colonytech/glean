import quantum_coeff_subtract

namespace Glean.Quantum.Coeff.Dispatch

open NatLimbs

def magnitude (x : Signed) : Nat := decode x.limbs

def flag (test : Bool) : Nat := if test then 1 else 0

/-- the native high-to-low scan uses an exact mismatch count and changes the
comparison bit only at the first unequal limb. -/
def descending (left right : Nat → UInt64) (seen : Nat) (less : Bool) : Nat → Nat × Bool
  | 0 => (seen, less)
  | n + 1 =>
    descending left right (seen + flag (decide (left n ≠ right n)))
      (less ^^ (decide (seen = 0) && decide (left n < right n))) n

private theorem sealed_order (left right : Nat → UInt64) (n seen : Nat) (less : Bool)
    (sealed : 0 < seen) :
    0 < (descending left right seen less n).1 ∧
    (descending left right seen less n).2 = less := by
  induction n generalizing seen less with
  | zero => exact ⟨sealed, rfl⟩
  | succ n ih =>
    simp only [descending, decide_eq_false (Nat.ne_of_gt sealed), Bool.false_and, Bool.xor_false]
    apply ih
    exact Nat.lt_of_lt_of_le sealed (Nat.le_add_right ..)

theorem scan_count_fits (left right : Nat → UInt64) (n seen : Nat) (less : Bool)
    (fits : seen + n < base) : (descending left right seen less n).1 < base := by
  induction n generalizing seen less with
  | zero => simpa [descending] using fits
  | succ n ih =>
    rw [descending]
    have bit : flag (decide (left n ≠ right n)) ≤ 1 := by
      unfold flag
      split <;> decide
    apply ih
    omega

private theorem high_word_dominates (left right : Nat → UInt64) (n : Nat)
    (less : left n < right n) : prefix_value left (n + 1) < prefix_value right (n + 1) := by
  have prior := prefix_bound left n
  have word := UInt64.lt_iff_toNat_lt.mp less
  have scaled := Nat.mul_le_mul_left (base ^ n) word
  change base ^ n * ((left n).toNat + 1) ≤ base ^ n * (right n).toNat at scaled
  rw [Nat.mul_add, Nat.mul_one] at scaled
  simp only [prefix_value]
  omega

theorem native_order_prefix (left right : Nat → UInt64) (width : Nat) :
    ((descending left right 0 false width).1 = 0 ↔
      prefix_value left width = prefix_value right width) ∧
    ((descending left right 0 false width).2 = true ↔
      prefix_value left width < prefix_value right width) := by
  induction width with
  | zero => simp [descending, prefix_value]
  | succ n ih =>
    by_cases same : left n = right n
    · simp [descending, flag, same, prefix_value, ih]
    · have visit : descending left right 0 false (n + 1) =
          descending left right 1 (decide (left n < right n)) n := by
        simp [descending, flag, same]
      rw [visit]
      have sealed := sealed_order left right n 1 (decide (left n < right n)) (by decide)
      rw [sealed.2]
      simp only [Nat.ne_of_gt sealed.1, false_iff]
      by_cases less : left n < right n
      · have across :=  high_word_dominates left right n less
        simp [less, across, Nat.ne_of_lt across]
      · have greater : right n < left n := by
          rw [UInt64.lt_iff_toNat_lt] at less ⊢
          have neq : (left n).toNat ≠ (right n).toNat := fun h => same (UInt64.toNat_inj.mp h)
          omega
        have across :=  high_word_dominates right left n greater
        simp [less, Nat.ne_of_gt across, Nat.not_lt_of_gt across]

structure Selection where
  subtract : Bool
  right_first : Bool
  negative : Bool
  zero : Bool
  deriving DecidableEq, Repr

/-- the selector drives two immutable magnitude operands and a fresh result lane. -/
def select (left right : Signed) (less equal : Bool) : Selection :=
  let subtract := left.negative ^^ right.negative
  let right_first := subtract && less
  let cancel := subtract && equal
  let empty := decide (left.limbs.length = 0) && decide (right.limbs.length = 0)
  let sign := if right_first then right.negative else left.negative
  ⟨subtract, right_first, sign && !cancel, cancel || empty⟩

def signed_plan (left right : Signed) : Selection :=
  select left right (decide (magnitude left < magnitude right))
    (decide (magnitude left = magnitude right))

def native_plan (left right : Signed) : Selection :=
  let width := max left.limbs.length right.limbs.length
  let order := descending (word left) (word right) 0 false width
  select left right order.2 (decide (order.1 = 0))

theorem native_plan_exact (left right : Signed) : native_plan left right = signed_plan left right := by
  let width := max left.limbs.length right.limbs.length
  let order := descending (word left) (word right) 0 false width
  have eq := native_order_prefix (word left) (word right) width
  change (order.1 = 0 ↔ _) ∧ (order.2 = true ↔ _) at eq
  rw [Subtract.padded_prefix left width (Nat.le_max_left ..),
    Subtract.padded_prefix right width (Nat.le_max_right ..)] at eq
  have same : decide (order.1 = 0) = decide (magnitude left = magnitude right) :=
    by
      unfold magnitude
      by_cases zero : order.1 = 0
      · simp [zero, eq.1.mp zero]
      · simp [zero, mt eq.1.mpr zero]
  have less : order.2 = decide (magnitude left < magnitude right) := by
    cases h : order.2
    · have no : ¬ magnitude left < magnitude right := by
        intro yes
        have impossible := eq.2.mpr yes
        rw [h] at impossible
        contradiction
      simp [no]
    · have yes : magnitude left < magnitude right := eq.2.mp h
      simp [yes]
  change select left right order.2 (decide (order.1 = 0)) = _
  rw [same, less]
  rfl

def selected_magnitude (left right : Signed) (plan : Selection) : Nat :=
  if !plan.subtract then magnitude left + magnitude right
  else if plan.right_first then magnitude right - magnitude left
  else magnitude left - magnitude right

def apply_plan (left right : Signed) (plan : Selection) : Signed :=
  from_parts plan.negative (selected_magnitude left right plan)

theorem use_addition_iff (left right : Signed) :
    (signed_plan left right).subtract = false ↔ left.negative = right.negative := by
  cases hl : left.negative <;> cases hr : right.negative <;> simp [signed_plan, select, hl, hr]

theorem switched_operands_ordered (left right : Signed)
    (subtract : (signed_plan left right).subtract = true) :
    (if (signed_plan left right).right_first then magnitude left ≤ magnitude right
      else magnitude right ≤ magnitude left) := by
  by_cases less : magnitude left < magnitude right
  · have swapped : (signed_plan left right).right_first = true := by
      simpa [signed_plan, select, less] using subtract
    simp [swapped, Nat.le_of_lt less]
  · have swapped : (signed_plan left right).right_first = false := by
      simp [signed_plan, select, less]
    simp [swapped, Nat.le_of_not_gt less]

theorem dispatch_value (left right : Signed) :
    value (apply_plan left right (signed_plan left right)) = value left + value right := by
  rw [apply_plan, value_from_parts]
  cases hl : left.negative <;> cases hr : right.negative <;>
    by_cases less : magnitude left < magnitude right <;>
    by_cases equal : magnitude left = magnitude right <;>
    simp [selected_magnitude, signed_plan, select, value, hl, hr, less, equal] <;>
    unfold magnitude at * <;> omega

theorem dispatch_exact (left right : Signed) :
    apply_plan left right (native_plan left right) = add left right := by
  rw [native_plan_exact]
  exact value_injective ((dispatch_value left right).trans (value_add left right).symm)

theorem plan_zero (left right : Signed) :
    (signed_plan left right).zero = true ↔ value left + value right = 0 := by
  cases hl : left.negative <;> cases hr : right.negative <;>
    simp [signed_plan, select, value, hl, hr,
      ← normalized_zero_iff _ left.normalized, ← normalized_zero_iff _ right.normalized] <;>
    (try simp [magnitude]) <;> omega

theorem selector_zero_sign (left right : Signed)
    (zero : (signed_plan left right).zero = true) :
    (signed_plan left right).negative = false := by
  have sum := (plan_zero left right).mp zero
  cases hl : left.negative <;> cases hr : right.negative
  · simp [signed_plan, select, hl, hr]
  · have equal : magnitude left = magnitude right := by
      simp [value, hl, hr] at sum
      unfold magnitude
      omega
    simp [signed_plan, select, hl, hr, equal]
  · have equal : magnitude left = magnitude right := by
      simp [value, hl, hr] at sum
      unfold magnitude
      omega
    simp [signed_plan, select, hl, hr, equal]
  · simp [value, hl, hr] at sum
    have empty : left.limbs = [] := (normalized_zero_iff _ left.normalized).mp (by omega)
    exact Bool.noConfusion (hl.symm.trans (left.zero_sign empty))

theorem canonical_zero (left right : Signed) :
    (native_plan left right).zero = true ↔
    (apply_plan left right (native_plan left right)).limbs = [] ∧
    (apply_plan left right (native_plan left right)).negative = false := by
  rw [native_plan_exact, plan_zero, ← signed_zero, dispatch_value]

theorem opposite_equal_cancels (left right : Signed)
    (opposite : left.negative ≠ right.negative) (equal : magnitude left = magnitude right) :
    (apply_plan left right (native_plan left right)).limbs = [] ∧
    (apply_plan left right (native_plan left right)).negative = false := by
  apply (canonical_zero left right).mp
  rw [native_plan_exact]
  cases hl : left.negative <;> cases hr : right.negative <;>
    simp [signed_plan, select, hl, hr, equal] at opposite ⊢

#print axioms scan_count_fits
#print axioms native_order_prefix
#print axioms native_plan_exact
#print axioms use_addition_iff
#print axioms switched_operands_ordered
#print axioms dispatch_value
#print axioms dispatch_exact
#print axioms plan_zero
#print axioms selector_zero_sign
#print axioms canonical_zero
#print axioms opposite_equal_cancels

end Glean.Quantum.Coeff.Dispatch
