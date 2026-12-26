import quantum_index
import qbit.state

namespace Glean.Quantum.Nest

open leanonme.jolt_spec leanonme.cavity_core
open qbit.coordinates

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-! the zero value, shared child and distinct children have the same split and join
    meaning as the pair held by qbit. -/
inductive Half where
  | leaf (value : Amp)
  | shared (child : Half)
  | pair (lo hi : Option Half)

def pack : (depth : Nat) → nested Amp depth → Option Half
  | 0, value => if value = Amp.zero then none else some (.leaf value)
  | depth + 1, (lo, hi) =>
    let left := pack depth lo
    let right := pack depth hi
    if left = right then left.map Half.shared else some (.pair left right)

def empty : (depth : Nat) → nested Amp depth
  | 0 => Amp.zero
  | depth + 1 => (empty depth, empty depth)

def unpack : (depth : Nat) → Option Half → nested Amp depth
  | 0 => fun tree => match tree with
    | some (.leaf value) => value
    | _ => Amp.zero
  | depth + 1 => fun tree => match tree with
    | some (.shared child) => (unpack depth (some child), unpack depth (some child))
    | some (.pair lo hi) => (unpack depth lo, unpack depth hi)
    | _ => (empty depth, empty depth)

@[simp] theorem unpack_absent (depth : Nat) : unpack depth none = empty depth := by
  cases depth <;> rfl

theorem unpack_pack (depth : Nat) (tree : nested Amp depth) :
    unpack depth (pack depth tree) = tree := by
  induction depth with
  | zero =>
    change Amp at tree
    simp only [pack]
    split
    · rename_i is_zero; exact is_zero.symm
    · rfl
  | succ depth ih =>
    change nested Amp depth × nested Amp depth at tree
    obtain ⟨lo, hi⟩ := tree
    simp only [pack]
    by_cases equal : pack depth lo = pack depth hi
    · have same : lo = hi := (ih lo).symm.trans (congrArg (unpack depth) equal |>.trans (ih hi))
      subst hi
      rw [ite_eq_left rfl]
      cases seen : pack depth lo with
      | none =>
        change (empty depth, empty depth) = (lo, lo)
        have h := ih lo
        rw [seen, unpack_absent] at h
        rw [h]
      | some child =>
        change (unpack depth (some child), unpack depth (some child)) = (lo, lo)
        have h := ih lo
        rw [seen] at h
        rw [h]
    · rw [ite_eq_right equal]
      change (unpack depth (pack depth lo), unpack depth (pack depth hi)) = (lo, hi)
      rw [ih, ih]

theorem exact_read (depth : Nat) (f : qbit.coordinates.address depth → Amp)
    (index : qbit.coordinates.address depth) :
    join depth (unpack depth (pack depth (qbit.coordinates.split depth f))) index = f index := by
  rw [unpack_pack, join_split]

theorem empty_read (depth : Nat) (index : qbit.coordinates.address depth) :
    join depth (unpack depth none) index = Amp.zero := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    change Bool × qbit.coordinates.address depth at index
    obtain ⟨branch, tail⟩ := index
    have h := ih tail
    rw [unpack_absent] at h
    cases branch <;> exact h

theorem shared_read (depth : Nat) (child : Half) (index : qbit.coordinates.address depth) :
    join (depth + 1) (unpack (depth + 1) (some (.shared child))) (false, index) =
    join (depth + 1) (unpack (depth + 1) (some (.shared child))) (true, index) := by
  rfl

/-- the native tree walks from the most significant remaining address bit. -/
def position : (depth : Nat) → qbit.coordinates.address depth → Nat
  | 0, _ => 0
  | depth + 1, (branch, rest) => (if branch then 2 ^ depth else 0) + position depth rest

theorem position_bound (depth : Nat) (index : qbit.coordinates.address depth) : position depth index < 2 ^ depth := by
  induction depth with
  | zero => simp [position]
  | succ depth ih =>
    change Bool × qbit.coordinates.address depth at index
    obtain ⟨branch, rest⟩ := index
    have inside := ih rest
    cases branch <;> simp [position, Nat.pow_succ] <;> omega

theorem position_injective (depth : Nat) {x y : qbit.coordinates.address depth}
    (same : position depth x = position depth y) : x = y := by
  induction depth with
  | zero => cases x; cases y; rfl
  | succ depth ih =>
    change Bool × qbit.coordinates.address depth at x y
    obtain ⟨b, x⟩ := x
    obtain ⟨c, y⟩ := y
    have left := position_bound depth x
    have right := position_bound depth y
    cases b <;> cases c <;> simp [position] at same ⊢
    · cases ih same; rfl
    · omega
    · omega
    · cases ih same; rfl

theorem cavity_read (depth : Nat) (f : qbit.coordinates.address depth → Amp)
    (index : qbit.coordinates.address depth) (fits : position depth index < NatLimbs.base)
    (entry : unified_cavity) :
    ∃ transition : cavity_transition,
      let moved := transition.fwd entry
      moved.particle.w0.toNat + 2 ^ 32 * moved.particle.w1.toNat = position depth index ∧
        join depth (unpack depth (pack depth (qbit.coordinates.split depth f))) index = f index ∧
        transition.rev moved = entry ∧
        (cavity_confined entry → cavity_confined moved) := by
  let word := NatLimbs.read (NatLimbs.encode (position depth index)) 0
  let target : Glean.Address := ⟨UInt32.ofNat word.toNat, UInt32.ofNat (word.toNat / 2 ^ 32), 0, 0⟩
  have readback := NatLimbs.cavity_limb_read (position depth index) 0 entry
  refine ⟨Glean.move entry.particle target, ?_, exact_read depth f index, readback.2.1, readback.2.2⟩
  have selected := readback.1
  change ((Glean.move entry.particle target).fwd entry).particle.w0.toNat +
    2 ^ 32 * ((Glean.move entry.particle target).fwd entry).particle.w1.toNat =
      position depth index / NatLimbs.base ^ 0 % NatLimbs.base at selected
  simpa only [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt fits] using selected

/-- a reversible change to one occurrence leaves every other occurrence readable. -/
def edit (depth : Nat) (index : qbit.coordinates.address depth) (delta : Amp)
    (f : qbit.coordinates.address depth → Amp) (atIndex : qbit.coordinates.address depth) : Amp :=
  if atIndex = index then (f atIndex).add delta else f atIndex

def negate (delta : Amp) : Amp := ⟨-delta.a, -delta.b, -delta.c, -delta.d⟩

theorem edit_other (depth : Nat) (f : qbit.coordinates.address depth → Amp)
    (index other : qbit.coordinates.address depth) (different : other ≠ index) (delta : Amp) :
    join depth (unpack depth (pack depth (qbit.coordinates.split depth (edit depth index delta f)))) other = f other := by
  rw [exact_read, edit, ite_eq_right different]

theorem edit_return (depth : Nat) (f : qbit.coordinates.address depth → Amp)
    (index : qbit.coordinates.address depth) (delta : Amp) :
    pack depth (qbit.coordinates.split depth (edit depth index (negate delta) (edit depth index delta f))) =
      pack depth (qbit.coordinates.split depth f) := by
  have undo (x y : Amp) : (x.add y).add (negate y) = x := by
    cases x; cases y
    simp [Amp.add, negate, Int.add_neg_cancel_right]
  have returned : edit depth index (negate delta) (edit depth index delta f) = f := by
    funext other
    by_cases same : other = index
    · simp [edit, same, undo]
    · simp [edit, same]
  rw [returned]

theorem pack_shared (depth : Nat) (child : nested Amp depth) :
    pack (depth + 1) (child, child) = (pack depth child).map Half.shared := by
  simp [pack]

theorem pack_distinct (depth : Nat) (lo hi : nested Amp depth) (different : lo ≠ hi) :
    pack (depth + 1) (lo, hi) = some (.pair (pack depth lo) (pack depth hi)) := by
  have different_packed : pack depth lo ≠ pack depth hi := by
    intro same
    apply different
    have selected := congrArg (unpack depth) same
    simpa only [unpack_pack] using selected
  rw [pack, ite_eq_right different_packed]

theorem high_bit_expression : (0 : UInt64) - 9223372036854775807 - 1 = 9223372036854775808 := by
  decide

#print axioms high_bit_expression
#print axioms unpack_pack
#print axioms exact_read
#print axioms empty_read
#print axioms shared_read
#print axioms position_bound
#print axioms position_injective
#print axioms cavity_read
#print axioms edit_other
#print axioms edit_return
#print axioms pack_shared
#print axioms pack_distinct

end

end Glean.Quantum.Nest
