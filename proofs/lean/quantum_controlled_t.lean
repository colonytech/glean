import quantum_ring
import quantum_coeff_sum
import Init.Data.SInt.Lemmas

namespace Glean.Quantum.ControlledT

open Coeff Cyclotomic NatLimbs leanonme.cavity_core

def turn : Amp := ⟨0, 1, 0, 0⟩
def active : Amp := ⟨1, 0, 1, 0⟩

def table_entry (column : Nat) : Amp :=
  if column = 3 then active else root_two

/-- each coordinate is the signed sum of two unit products from the actual gate row. -/
def routed_pair (x : Amp) (taken : Bool) (which : Fin 4) : Int × Int × Bool :=
  if taken then
    match which.val with
    | 0 => (x.a, x.c, true)
    | 1 => (x.b, x.d, true)
    | 2 => (x.a, x.c, false)
    | _ => (x.b, x.d, false)
  else
    match which.val with
    | 0 => (x.b, x.d, true)
    | 1 => (x.a, x.c, false)
    | 2 => (x.b, x.d, false)
    | _ => (x.c, x.a, true)

theorem active_coordinates (x : Amp) :
    active.mul x = ⟨x.a - x.c, x.b - x.d, x.a + x.c, x.b + x.d⟩ := by
  rcases x with ⟨a,b,c,d⟩
  simp [active, Amp.mul, Int.add_comm]

theorem routed_coordinate (x : Amp) (column : Nat) (which : Fin 4) :
    let pick := routed_pair x (decide (column = 3)) which
    pick.1 + (if pick.2.2 then -pick.2.1 else pick.2.1) =
      coordinate ((table_entry column).mul x) which := by
  have width := which.isLt
  have cases : which.val = 0 ∨ which.val = 1 ∨ which.val = 2 ∨ which.val = 3 := by omega
  by_cases take : column = 3
  · rcases cases with slot | slot | slot | slot <;>
      simp [routed_pair, table_entry, take, coordinate, slot, active_coordinates, Int.sub_eq_add_neg]
  · have root := lift_root_coordinates x
    unfold lift_root at root
    rcases cases with slot | slot | slot | slot <;>
      simp [routed_pair, table_entry, take, coordinate, slot, root, Int.sub_eq_add_neg]

theorem active_lift (x : Amp) : active.mul x = lift_root (turn.mul x) := by
  rcases x with ⟨a,b,c,d⟩
  rw [active_coordinates, lift_root_coordinates]
  simp [turn, Amp.mul]
  congr 1 <;> omega

private theorem unit_born (x : Amp) : (turn.mul x).likelihood = x.likelihood := by
  rcases x with ⟨a,b,c,d⟩
  simp only [turn, Amp.mul, Amp.likelihood, Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero,
    Int.sub_zero, Int.zero_sub]
  congr 1 <;> grind

theorem gate_preserves_born (x : Amp) (column : Nat) :
    ((table_entry column).mul x).likelihood = (2 * x.likelihood.1, 2 * x.likelihood.2) := by
  by_cases taken : column = 3
  · rw [table_entry, ite_eq_left taken, active_lift, lifted_born, unit_born]
  · rw [table_entry, ite_eq_right taken]
    exact lifted_born x

def word_magnitude (word : Int64) : UInt64 :=
  if word.toInt < 0 then 0 - word.toUInt64 else word.toUInt64

def stage_operand (word : Int64) (flip : Bool) : Signed :=
  from_parts (decide (word.toInt < 0) ^^ flip) (word_magnitude word).toNat

private theorem signed_pattern (word : Int64) :
    word.toInt =
      if 2 * word.toUInt64.toNat < base then (word.toUInt64.toNat : Int)
      else (word.toUInt64.toNat : Int) - (base : Int) := by
  have exact := BitVec.toInt_eq_toNat_cond word.toBitVec
  rw [Int64.toInt_toBitVec, Int64.toNat_toBitVec] at exact
  exact exact

theorem stage_exact (word : Int64) (flip : Bool) :
    value (stage_operand word flip) = if flip then -word.toInt else word.toInt := by
  let raw := word.toUInt64.toNat
  have fits : raw < base := word.toUInt64.toNat_lt
  have positive : 0 < base := base_positive
  have read := signed_pattern word
  change word.toInt = (if 2 * raw < base then (raw : Int) else (raw : Int) - (base : Int)) at read
  by_cases small : 2 * raw < base
  · rw [ite_eq_left small] at read
    have no_sign : ¬ word.toInt < 0 := by omega
    rw [stage_operand, value_from_parts, word_magnitude, ite_eq_right no_sign, decide_eq_false no_sign, read]
    cases flip <;> rfl
  · rw [ite_eq_right small] at read
    have is_negative : word.toInt < 0 := by omega
    have room : base - raw < base := by omega
    have magnitude : (0 - word.toUInt64).toNat = base - raw := by
      rw [UInt64.toNat_sub]
      change (base - raw + 0) % base = _
      rw [Nat.add_zero, Nat.mod_eq_of_lt room]
    rw [stage_operand, value_from_parts, word_magnitude, ite_eq_left is_negative, magnitude,
      decide_eq_true is_negative, read]
    cases flip <;> simp <;> omega

private theorem one_word (n : Nat) (small : n < base) : (encode n).length ≤ 1 := by
  by_cases empty : n = 0
  · simp [empty]
  · rw [encode_positive _ (Nat.pos_of_ne_zero empty), Nat.div_eq_zero_iff_lt base_positive |>.mpr small, encode_zero]
    exact Nat.le_refl 1

private theorem two_words (n : Nat) (small : n < base * base) : (encode n).length ≤ 2 := by
  by_cases empty : n = 0
  · simp [empty]
  · rw [encode_positive _ (Nat.pos_of_ne_zero empty), List.length_cons]
    exact Nat.succ_le_succ (one_word _ ((Nat.div_lt_iff_lt_mul base_positive).mpr small))

private theorem word_abs (word : Int64) : word.toInt.natAbs ≤ 2 ^ 63 := by
  have lower := word.le_toInt
  have upper := word.toInt_lt
  omega

theorem phase_sum_shape (left right : Int64) (flip : Bool) :
    let lhs := stage_operand left false
    let rhs := stage_operand right flip
    let digits := Sum.composed_digits lhs rhs
    let expected := pack (left.toInt + (if flip then -right.toInt else right.toInt))
    digits = expected.limbs ∧ (Dispatch.native_plan lhs rhs).negative = expected.negative ∧ digits.length ≤ 2 := by
  let lhs := stage_operand left false
  let rhs := stage_operand right flip
  have check : add lhs rhs = pack (left.toInt + (if flip then -right.toInt else right.toInt)) := by
    apply value_injective
    rw [value_add, value_pack]
    simp only [lhs, rhs, stage_exact, Bool.false_eq_true, ite_false]
  have exact := Sum.composed_result_exact lhs rhs
  rw [check] at exact
  refine ⟨exact.1, exact.2.1, ?_⟩
  rw [exact.1]
  apply two_words
  have total := Int.natAbs_add_le left.toInt (if flip then -right.toInt else right.toInt)
  have l := word_abs left
  have r : (if flip then -right.toInt else right.toInt).natAbs ≤ 2 ^ 63 := by
    cases flip <;> simpa using word_abs right
  exact Nat.lt_of_le_of_lt (Nat.le_trans total (Nat.add_le_add l r))
    (by decide : 2 ^ 63 + 2 ^ 63 < base * base)

theorem stage_digits (word : Int64) (flip : Bool) :
    let magnitude := (word_magnitude word).toNat
    (stage_operand word flip).limbs = (if magnitude = 0 then [] else [magnitude]) ∧
    (stage_operand word flip).negative =
      (if magnitude = 0 then false else decide (word.toInt < 0) ^^ flip) := by
  let magnitude := (word_magnitude word).toNat
  change encode magnitude = _ ∧ _ = _
  refine ⟨?_, rfl⟩
  change encode magnitude = (if magnitude = 0 then [] else [magnitude])
  have fits : magnitude < base := (word_magnitude word).toNat_lt
  by_cases empty : magnitude = 0
  · simp [empty]
  · rw [ite_eq_right empty, encode_positive _ (Nat.pos_of_ne_zero empty),
      Nat.div_eq_zero_iff_lt base_positive |>.mpr fits, encode_zero, Nat.mod_eq_of_lt fits]

theorem wide_phase_fixture :
    let source : Amp := ⟨-(2 ^ 63), 7, -(2 ^ 63), -9⟩
    (table_entry 3).mul source = ⟨0, 16, -(2 ^ 64), -2⟩ ∧
      (table_entry 1).mul source = ⟨16, -(2 ^ 64), -2, 0⟩ := by
  decide


theorem controlled_cavity_sum (left right : Int64) (flip : Bool) (entry : unified_cavity)
    (source : pack entry.light_accum = stage_operand left false) :
    let next := add_transition (stage_operand right flip)
    Sum.composed_digits (stage_operand left false) (stage_operand right flip) = (pack (next.fwd entry).light_accum).limbs ∧
      next.rev (next.fwd entry) = entry ∧
      (cavity_confined entry → cavity_confined (next.fwd entry)) := by
  dsimp only
  have steps := Sum.composed_cavity_sum (stage_operand left false) (stage_operand right flip) entry source
  exact ⟨steps.1, steps.2.2.1, steps.2.2.2.2⟩

#print axioms active_coordinates
#print axioms routed_coordinate
#print axioms active_lift
#print axioms gate_preserves_born
#print axioms stage_exact
#print axioms stage_digits
#print axioms wide_phase_fixture
#print axioms phase_sum_shape
#print axioms controlled_cavity_sum

end Glean.Quantum.ControlledT
