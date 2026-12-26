import quantum_boundary

namespace Glean.LinuxTablet

open leanonme.cavity_core

def fixedPoint (axis extent : Nat) : Nat :=
  axis * (extent * 256) / 32768

theorem axis_word_bounds (axis extent : Nat) (axisFits : axis < 32768)
    (sizePositive : 0 < extent) (sizeFits : extent ≤ 8388608) :
    axis * (extent * 256) < 2 ^ 64 ∧
      fixedPoint axis extent < 2 ^ 31 ∧ fixedPoint axis extent / 256 < extent := by
  have product : axis * (extent * 256) < 32768 * (extent * 256) :=
    Nat.mul_lt_mul_of_pos_right axisFits (by omega)
  have pixel : fixedPoint axis extent < extent * 256 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).2
    simpa [fixedPoint, Nat.mul_comm] using product
  have capacity : 32768 * (extent * 256) ≤ 2 ^ 46 := by omega
  exact ⟨by omega, by omega, (Nat.div_lt_iff_lt_mul (by decide)).2 pixel⟩

abbrev Glass := Fin 64 → BitVec 32

def report (x y width height : Nat) (slot : Fin 64) : BitVec 32 :=
  if slot.val = 0 then BitVec.ofNat 32 (fixedPoint x width)
  else if slot.val = 1 then BitVec.ofNat 32 (fixedPoint y height)
  else if slot.val = 2 ∨ slot.val = 3 then 1
  else 0

theorem plane_layout :
    64 * 4 = 256 ∧ 4 * 4 ≤ 48 ∧ 256 = 5 * 48 + 16 := by decide

theorem only_first_span (x y width height : Nat) (slot : Fin 64)
    (later : 48 ≤ 4 * slot.val) : report x y width height slot = 0 := by
  have n0 : slot.val ≠ 0 := by omega
  have n1 : slot.val ≠ 1 := by omega
  have n2 : slot.val ≠ 2 := by omega
  have n3 : slot.val ≠ 3 := by omega
  simp [report, n0, n1, n2, n3]

theorem two_contacts :
    fixedPoint 10000 64 = 5000 ∧ fixedPoint 20000 48 = 7500 ∧
    fixedPoint 24000 64 = 12000 ∧ fixedPoint 6000 48 = 2250 ∧
    5000 / 256 = 19 ∧ 7500 / 256 = 29 ∧
    12000 / 256 = 46 ∧ 2250 / 256 = 8 := by decide

def held (contact : Glass) (crossings : Nat) : Glass :=
  if crossings = 0 then fun _ => 0 else contact

def forward (crossings : Nat) (prior report : Glass) : Glass :=
  if crossings = 0 then report else prior

def backward (earlierCrossings : Nat) (prior : Glass) : Glass :=
  if earlierCrossings = 0 then fun _ => 0 else prior

theorem hold_every_forward_crossing (contact : Glass) (crossings : Nat) :
    forward crossings (held contact crossings) contact = held contact (crossings + 1) := by
  by_cases zero : crossings = 0 <;> simp [forward, held, zero]

theorem hold_every_backward_crossing (contact : Glass) (crossings : Nat) :
    backward crossings (held contact (crossings + 1)) = held contact crossings := by
  by_cases zero : crossings = 0 <;> simp [backward, held, zero]

theorem bounded_glass_change (prior target : Glass) (slot : Fin 64) :
    prior slot ^^^ (prior slot ^^^ target slot) = target slot := by
  simp [← BitVec.xor_assoc]

theorem native_glass_return (entry : unified_cavity) (step : cavity_transition)
    (confined : cavity_confined entry) (glass : unified_cavity → BitVec 32) (observer : BitVec 32) :
    glean.quantum_return.observe_return step glass entry observer =
      (entry, observer ^^^ glass (step.fwd entry)) ∧
    cavity_confined (step.fwd entry) ∧ step.rev (step.fwd entry) = entry := by
  exact ⟨glean.quantum_return.observe_return_exact step glass entry observer,
    step.h_preserves_confinement entry confined, step.h_left_inv entry⟩

#print axioms axis_word_bounds
#print axioms plane_layout
#print axioms only_first_span
#print axioms two_contacts
#print axioms hold_every_forward_crossing
#print axioms hold_every_backward_crossing
#print axioms bounded_glass_change
#print axioms native_glass_return

end Glean.LinuxTablet
