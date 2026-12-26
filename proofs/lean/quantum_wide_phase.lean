import quantum_controlled_t

namespace Glean.Quantum.ControlledT

open Coeff Cyclotomic NatLimbs leanonme.cavity_core

def wide_stage (source : Signed) (flip : Bool) : Signed :=
  if flip then negate source else source

theorem wide_stage_digits (source : Signed) (flip : Bool) :
    (wide_stage source flip).limbs = source.limbs ∧
      (wide_stage source flip).negative =
        (if source.limbs = [] then false else source.negative ^^ flip) := by
  cases flip with
  | false =>
    by_cases empty : source.limbs = []
    · simp [wide_stage, empty, source.zero_sign empty]
    · simp [wide_stage, empty]
  | true =>
    by_cases empty : source.limbs = []
    · simp [wide_stage, negate, empty, source.zero_sign empty]
    · simp [wide_stage, negate, empty]

theorem wide_stage_value (source : Signed) (flip : Bool) :
    value (wide_stage source flip) = if flip then -value source else value source := by
  cases flip <;> simp [wide_stage, value_negate]

def route_left (selected : Bool) (lane : Fin 4) : Fin 4 :=
  if selected then
    if lane.val = 0 ∨ lane.val = 2 then 0 else 1
  else
    if lane.val = 0 then 1 else if lane.val = 1 then 0 else if lane.val = 2 then 1 else 2

def route_right (selected : Bool) (lane : Fin 4) : Fin 4 :=
  if selected then
    if lane.val = 0 ∨ lane.val = 2 then 2 else 3
  else
    if lane.val = 0 then 3 else if lane.val = 1 then 2 else if lane.val = 2 then 3 else 0

def route_flip (selected : Bool) (lane : Fin 4) : Bool :=
  if selected then decide (lane.val < 2) else decide (lane.val = 0 ∨ lane.val = 3)

theorem shared_routes (source : Amp) (selected : Bool) (lane : Fin 4) :
    routed_pair source selected lane =
      (coordinate source (route_left selected lane),
        coordinate source (route_right selected lane), route_flip selected lane) := by
  have within := lane.isLt
  have choices : lane.val = 0 ∨ lane.val = 1 ∨ lane.val = 2 ∨ lane.val = 3 := by omega
  cases selected <;> rcases choices with h | h | h | h <;>
    simp [routed_pair, route_left, route_right, route_flip, coordinate, h]

private theorem abs_value (source : Signed) : (value source).natAbs = decode source.limbs := by
  cases sign : source.negative <;> simp [value, sign]

private theorem length_from_limit (source : Signed) (width : Nat)
    (fit : decode source.limbs < base ^ width) : source.limbs.length ≤ width := by
  by_cases short : source.limbs.length ≤ width
  · exact short
  · have present : source.limbs ≠ [] := by
      intro empty
      simp [empty] at short
    have floor := magnitude_floor source.limbs source.normalized present
    have scale := Nat.pow_le_pow_right base_positive (show width ≤ source.limbs.length - 1 by omega)
    omega

theorem wide_sum_extent (left right : Signed) (pitch : Nat)
    (size_l : left.limbs.length ≤ pitch) (size_r : right.limbs.length ≤ pitch) :
    (add left right).limbs.length ≤ pitch + 1 := by
  have le_l := Nat.lt_of_lt_of_le (magnitude_below left.limbs left.normalized)
    (Nat.pow_le_pow_right base_positive size_l)
  have le_r := Nat.lt_of_lt_of_le (magnitude_below right.limbs right.normalized)
    (Nat.pow_le_pow_right base_positive size_r)
  have total := Int.natAbs_add_le (value left) (value right)
  rw [← value_add, abs_value, abs_value, abs_value] at total
  have scale := Nat.mul_le_mul_left (base ^ pitch) base_multiple
  change base ^ pitch * 2 ≤ base ^ pitch * base at scale
  rw [Nat.mul_two] at scale
  apply length_from_limit
  rw [Nat.pow_succ]
  omega

theorem canonical_phase_sum (left right : Signed) (flip : Bool) (pitch : Nat)
    (size_l : left.limbs.length ≤ pitch) (size_r : right.limbs.length ≤ pitch) :
    let rhs := wide_stage right flip
    let res := add left rhs
    Sum.composed_digits left rhs = res.limbs ∧
      (Dispatch.native_plan left rhs).negative = res.negative ∧
      res.limbs.length ≤ pitch + 1 ∧
      value res = value left + (if flip then -value right else value right) := by
  let rhs := wide_stage right flip
  have native := Sum.composed_result_exact left rhs
  have keeps : rhs.limbs.length ≤ pitch := by
    change (wide_stage right flip).limbs.length ≤ pitch
    rw [(wide_stage_digits right flip).1]
    exact size_r
  refine ⟨native.1, native.2.1, wide_sum_extent left rhs pitch size_l keeps, ?_⟩
  rw [value_add, wide_stage_value]

def amplitude (lanes : Fin 4 → Signed) : Amp :=
  ⟨value (lanes 0), value (lanes 1), value (lanes 2), value (lanes 3)⟩

theorem wide_port_coordinate (lanes : Fin 4 → Signed) (column : Nat) (lane : Fin 4) :
    let active := decide (column = 3)
    let lhs := lanes (route_left active lane)
    let rhs := wide_stage (lanes (route_right active lane)) (route_flip active lane)
    value (add lhs rhs) = coordinate ((table_entry column).mul (amplitude lanes)) lane := by
  have selected := routed_coordinate (amplitude lanes) column lane
  rw [shared_routes] at selected
  have get (part : Fin 4) : coordinate (amplitude lanes) part = value (lanes part) := by
    have inside := part.isLt
    have cases : part.val = 0 ∨ part.val = 1 ∨ part.val = 2 ∨ part.val = 3 := by omega
    rcases cases with h | h | h | h
    · have same : part = 0 := Fin.ext h
      rw [same]
      rfl
    · have same : part = 1 := Fin.ext h
      rw [same]
      rfl
    · have same : part = 2 := Fin.ext h
      rw [same]
      rfl
    · have same : part = 3 := Fin.ext h
      rw [same]
      rfl
  simpa only [value_add, wide_stage_value, get] using selected

theorem phase_slot_fits (entry pitch lane limb : Nat)
    (positive : 0 < pitch) (fits : pitch < base)
    (row_fits : entry * 4 + 3 ≤ (base - 1 - (pitch - 1)) / pitch)
    (coordinate : lane < 4) (inside : limb < pitch) :
    (entry * 4 + lane) * pitch + limb < base := by
  have limit := (Nat.le_div_iff_mul_le positive).mp row_fits
  have earlier := Nat.mul_le_mul_right pitch (show entry * 4 + lane ≤ entry * 4 + 3 by omega)
  have zero := base_positive
  omega

theorem phase_slots_disjoint (pitch row other here there : Nat) (ordered : row < other)
    (inside : here < pitch) : row * pitch + here < other * pitch + there := by
  have next := Nat.mul_le_mul_right pitch (Nat.succ_le_of_lt ordered)
  change (row + 1) * pitch ≤ other * pitch at next
  rw [Nat.add_mul, Nat.one_mul] at next
  omega

theorem native_phase_slot (row pitch limb : Nat) (nonempty : 0 < pitch)
    (word_pitch : pitch < base) (inside : limb < pitch)
    (slot_fits : row * pitch + limb < base) :
    (UInt64.ofNat row * UInt64.ofNat pitch + UInt64.ofNat limb).toNat =
      row * pitch + limb := by
  have product := Nat.lt_of_le_of_lt (Nat.le_add_right (row * pitch) limb) slot_fits
  have unit := Nat.mul_le_mul_left row (Nat.succ_le_of_lt nonempty)
  change row * 1 ≤ row * pitch at unit
  rw [Nat.mul_one] at unit
  have row_fits := Nat.lt_of_le_of_lt unit product
  have limb_fits := Nat.lt_trans inside word_pitch
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show row < 2 ^ 64 from row_fits),
    Nat.mod_eq_of_lt (show pitch < 2 ^ 64 from word_pitch),
    Nat.mod_eq_of_lt (show limb < 2 ^ 64 from limb_fits),
    Nat.mod_eq_of_lt (show row * pitch < 2 ^ 64 from product),
    Nat.mod_eq_of_lt (show row * pitch + limb < 2 ^ 64 from slot_fits)]

theorem phase_output_slot (pitch lane limb : Nat) (room : pitch < 2 ^ 62)
    (coordinate : lane < 4) (inside : limb < pitch + 1) :
    lane * (pitch + 1) + limb < base := by
  have earlier := Nat.mul_le_mul_right (pitch + 1) (show lane ≤ 3 by omega)
  rw [Nat.mul_comm 3 (pitch + 1)] at earlier
  change lane * (pitch + 1) + limb < 18446744073709551616
  change pitch < 4611686018427387904 at room
  omega

theorem nested_phase_fixture :
    let source : Amp := ⟨(base : Int) ^ 3 - 1, -(2 * (base : Int) + 7), 1, (base : Int) + 9⟩
    (table_entry 3).mul source =
      ⟨(base : Int) ^ 3 - 2, -(3 * (base : Int) + 16), (base : Int) ^ 3, 2 - (base : Int)⟩ ∧
    (table_entry 1).mul source =
      ⟨-(3 * (base : Int) + 16), (base : Int) ^ 3, 2 - (base : Int), 2 - (base : Int) ^ 3⟩ := by
  decide

theorem cavity_wide_sum (left right : Signed) (flip : Bool) (entry : unified_cavity)
    (same : pack entry.light_accum = left) :
    let rhs := wide_stage right flip
    let step := add_transition rhs
    Sum.composed_digits left rhs = (pack (step.fwd entry).light_accum).limbs ∧
      step.rev (step.fwd entry) = entry ∧
      (cavity_confined entry → cavity_confined (step.fwd entry)) := by
  dsimp only
  have exact := Sum.composed_cavity_sum left (wide_stage right flip) entry same
  exact ⟨exact.1, exact.2.2.1, exact.2.2.2.2⟩

#print axioms wide_stage_digits
#print axioms shared_routes
#print axioms canonical_phase_sum
#print axioms wide_port_coordinate
#print axioms phase_slot_fits
#print axioms phase_slots_disjoint
#print axioms native_phase_slot
#print axioms phase_output_slot
#print axioms nested_phase_fixture
#print axioms cavity_wide_sum

end Glean.Quantum.ControlledT
