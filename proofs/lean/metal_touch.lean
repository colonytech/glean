import quantum_boundary

namespace Glean.MetalTouch

open leanonme.cavity_core

def fixedPoint (axis extent : Nat) : Nat := axis * (extent * 256) / 32768

theorem fixed_point_inside (axis extent : Nat) (sample : axis < 32768) (size : 0 < extent) :
    fixedPoint axis extent < extent * 256 := by
  have stride : 0 < extent * 256 := Nat.mul_pos size (by decide)
  rw [fixedPoint, Nat.div_lt_iff_lt_mul (by decide)]
  simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right sample stride

theorem pixel_inside (axis extent : Nat) (sample : axis < 32768) (size : 0 < extent) :
    fixedPoint axis extent / 256 < extent := by
  exact (Nat.div_lt_iff_lt_mul (by decide)).2 (fixed_point_inside axis extent sample size)

structure Pointer where
  x : Nat
  y : Nat
  id : Nat
  down : Bool
  deriving DecidableEq

def press (x y width height : Nat) : Pointer :=
  ⟨fixedPoint x width, fixedPoint y height, 1, true⟩

theorem sample_coordinates :
    press 10000 20000 64 48 = ⟨5000, 7500, 1, true⟩ ∧
    press 24000 6000 64 48 = ⟨12000, 2250, 1, true⟩ ∧
    5000 / 256 = 19 ∧ 7500 / 256 = 29 ∧
    12000 / 256 = 46 ∧ 2250 / 256 = 8 := by decide

def mark (p : Pointer) (row col : Nat) : BitVec 32 :=
  if p.down && p.y / 256 == row && p.x / 256 == col then 1020 else 0

def dab (p : Pointer) (prior : Nat → Nat → BitVec 32) (row col : Nat) : BitVec 32 :=
  prior row col ^^^ mark p row col

theorem dab_inverts (p : Pointer) (prior : Nat → Nat → BitVec 32) :
    dab p (dab p prior) = prior := by
  funext row col
  simp [dab, BitVec.xor_assoc]

theorem device_update_clears (word : BitVec 32) : (0 ^^^ word) ^^^ word = 0 := by
  simp

theorem split_queue_slot (count ix : Nat) (nonempty : 0 < count) :
    ix % count < count := Nat.mod_lt ix nonempty

theorem glass_layout :
    16 * (4 * 4) = 256 ∧
    256 = 5 * 48 + 16 ∧
    4 * 4 ≤ 48 ∧
    2 * 4 = 8 ∧
    8 * 16 = 128 := by decide

theorem port_return (entry : unified_cavity) (phase : cavity_transition)
    (confined : cavity_confined entry) (glass : unified_cavity → BitVec 32) (observer : BitVec 32) :
    glean.quantum_return.observe_return phase glass entry observer =
      (entry, observer ^^^ glass (phase.fwd entry)) ∧
    cavity_confined (phase.fwd entry) ∧ phase.rev (phase.fwd entry) = entry := by
  exact ⟨glean.quantum_return.observe_return_exact phase glass entry observer,
    phase.h_preserves_confinement entry confined, phase.h_left_inv entry⟩

#print axioms fixed_point_inside
#print axioms pixel_inside
#print axioms sample_coordinates
#print axioms dab_inverts
#print axioms device_update_clears
#print axioms split_queue_slot
#print axioms glass_layout
#print axioms port_return

end Glean.MetalTouch
