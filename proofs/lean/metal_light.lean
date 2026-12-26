import quantum_boundary

namespace Glean.MetalLight

open leanonme.cavity_core

def scanout (source : BitVec 32) : BitVec 32 :=
  (((source >>> 2) &&& 255) <<< 16) |||
    (((source >>> 12) &&& 255) <<< 8) |||
    ((source >>> 22) &&& 255)

def lightWord (r g b : BitVec 8) : BitVec 32 :=
  (r.zeroExtend 32 <<< 2) ||| (g.zeroExtend 32 <<< 12) ||| (b.zeroExtend 32 <<< 22)

def displayWord (r g b : BitVec 8) : BitVec 32 :=
  (r.zeroExtend 32 <<< 16) ||| (g.zeroExtend 32 <<< 8) ||| b.zeroExtend 32

theorem scanout_exact (r g b : BitVec 8) :
    scanout (lightWord r g b) = displayWord r g b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i inside
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [scanout, lightWord, displayWord]

def ink (row col : Nat) : BitVec 32 :=
  if (row / 8 + col / 8) % 2 = 0 then lightWord 232 96 40 else lightWord 28 152 224

def paint (plane : Nat → Nat → BitVec 32) (row col : Nat) : BitVec 32 :=
  plane row col ^^^ ink row col

theorem paint_inverse (plane : Nat → Nat → BitVec 32) : paint (paint plane) = plane := by
  funext row col
  simp [paint, BitVec.xor_assoc]

def dark (_row _col : Nat) : BitVec 32 := 0

def crossings (plane : Nat → Nat → BitVec 32) (row col : Nat) : List (BitVec 32) :=
  [scanout (plane row col), scanout (paint plane row col),
    scanout (paint plane row col), scanout (paint (paint plane) row col)]

theorem crossings_match (row col : Nat) :
    crossings dark row col = [0, scanout (ink row col), scanout (ink row col), 0] := by
  simp [crossings, paint, dark, scanout]

theorem fixture_pixels :
    ink 0 0 = 168166304 ∧ ink 0 8 = 940146800 ∧
    scanout (ink 0 0) = 0x00e86028 ∧ scanout (ink 0 8) = 0x001c98e0 := by decide

def byteOffset (width row col : Nat) : Nat := 4 * (row * width + col)

theorem scanline_bounds (height width row col : Nat) (ry : row < height) (cx : col < width) :
    byteOffset width row col + 4 ≤ height * width * 4 := by
  have rows : (row + 1) * width ≤ height * width := Nat.mul_le_mul_right width (by omega)
  rw [Nat.add_mul, Nat.one_mul] at rows
  simp only [byteOffset]
  omega

theorem scanout_layout :
    64 * 4 = 256 ∧ 48 * 256 = 12288 ∧ 8 + 5 * 4 = 28 ∧ 4 * 12288 = 49152 := by decide

theorem cavity_light (entry : unified_cavity) (step : cavity_transition)
    (confined : cavity_confined entry) (plane : unified_cavity → BitVec 32) (held : BitVec 32) :
    let readLight := fun s => scanout (plane s)
    glean.quantum_return.observe_return step readLight entry held =
      (entry, held ^^^ readLight (step.fwd entry)) ∧
    cavity_confined (step.fwd entry) ∧
    step.rev (step.fwd entry) = entry := by
  exact ⟨glean.quantum_return.observe_return_exact step _ entry held,
    step.h_preserves_confinement entry confined, step.h_left_inv entry⟩

#print axioms scanout_exact
#print axioms paint_inverse
#print axioms crossings_match
#print axioms fixture_pixels
#print axioms scanline_bounds
#print axioms scanout_layout
#print axioms cavity_light

end Glean.MetalLight
