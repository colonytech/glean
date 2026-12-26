import quantum_boundary

namespace Glean.LinuxScreen

open leanonme.cavity_core

def pixel (source : BitVec 32) : BitVec 32 :=
  (((source >>> 2) &&& 255) <<< 16) |||
  (((source >>> 12) &&& 255) <<< 8) |||
  ((source >>> 22) &&& 255)

def rgb10 (r g b : BitVec 8) : BitVec 32 :=
  (r.zeroExtend 32 <<< 2) ||| (g.zeroExtend 32 <<< 12) ||| (b.zeroExtend 32 <<< 22)

theorem pixel_exact (r g b : BitVec 8) :
    pixel (rgb10 r g b) = (r.zeroExtend 32 <<< 16) ||| (g.zeroExtend 32 <<< 8) ||| b.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i inside
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [pixel, rgb10]

def offset (stride row col : Nat) : Nat := row * stride + col * 4

theorem visible_bounds (width height stride mapped row col : Nat)
    (rowFits : row < height) (colFits : col < width)
    (lineFits : width * 4 ≤ stride) (planeFits : height * stride ≤ mapped) :
    offset stride row col + 4 ≤ mapped := by
  have rows : (row + 1) * stride ≤ height * stride := Nat.mul_le_mul_right stride rowFits
  rw [Nat.add_mul, Nat.one_mul] at rows
  simp [offset]
  omega

theorem distinct_rows (width stride row next left right : Nat)
    (order : row < next) (lineFits : width * 4 ≤ stride) (inside : left < width) :
    offset stride row left + 4 ≤ offset stride next right := by
  have rows : (row + 1) * stride ≤ next * stride := Nat.mul_le_mul_right stride order
  rw [Nat.add_mul, Nat.one_mul] at rows
  simp [offset]
  omega

theorem native_display_keeps_cavity
    (step : cavity_transition) (entry : unified_cavity)
    (confined : cavity_confined entry) (source : unified_cavity → BitVec 32) (held : BitVec 32) :
    let readPixel := fun state => pixel (source state)
    glean.quantum_return.observe_return step readPixel entry held =
      (entry, held ^^^ readPixel (step.fwd entry)) ∧
    cavity_confined (step.fwd entry) ∧ step.rev (step.fwd entry) = entry := by
  exact ⟨glean.quantum_return.observe_return_exact step _ entry held,
    step.h_preserves_confinement entry confined, step.h_left_inv entry⟩

#print axioms pixel_exact
#print axioms visible_bounds
#print axioms distinct_rows
#print axioms native_display_keeps_cavity

end Glean.LinuxScreen
