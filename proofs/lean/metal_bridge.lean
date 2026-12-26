import metal_ports

namespace Glean.MetalBridge

open leanonme.cavity_core

def glass (x y : Nat) : Glean.MetalTouch.Pointer :=
  Glean.MetalTouch.press x y 64 36

theorem glass_fits (x y : Nat) (rx : x < 32768) (ry : y < 32768) :
    (glass x y).x / 256 < 64 ∧ (glass x y).y / 256 < 36 :=
  ⟨Glean.MetalTouch.pixel_inside x 64 rx (by decide),
    Glean.MetalTouch.pixel_inside y 36 ry (by decide)⟩

theorem frame_word_fits (x y : Nat) (rx : x < 64) (ry : y < 36) :
    4 * (64 * y + x) + 3 < 64 * 36 * 4 := by omega

theorem cell_fits (x y : Nat) (rx : x < 64) (ry : y < 36) :
    (y / 4) * 16 + x / 4 < 144 := by omega

theorem pressure_shape :
    glass 10000 20000 = ⟨5000,5625,1,true⟩ ∧
    5000 / 256 = 19 ∧ 5625 / 256 = 21 ∧ 20 + 21 = 41 := by decide

def paint (word shade : BitVec 32) : BitVec 32 := word ^^^ shade

theorem paint_undo (word shade : BitVec 32) : paint (paint word shade) shade = word := by
  simp [paint, BitVec.xor_assoc]

def pulse (date sample pitch : Nat) : BitVec 16 :=
  if pitch = 0 then 0 else BitVec.ofInt 16 (if ((date * 400 + sample) / pitch) % 2 = 1 then 900 else -900)

theorem sound_undo (initial : BitVec 16) (date sample pitch : Nat) :
    initial + pulse date sample pitch - pulse date sample pitch = initial ∧
    initial - pulse date sample pitch + pulse date sample pitch = initial :=
  ⟨BitVec.add_sub_cancel _ _, BitVec.sub_add_cancel _ _⟩

theorem native_extent :
    2 * 32 = 64 ∧ 64 - 1 = 63 ∧ 63 * 4 = 252 ∧
    252 + 16 < 65536 ∧ 64 < 65536 ∧
    64 * 36 * 4 * 64 = 589824 ∧ 400 * 2 * 64 = 51200 := by decide

theorem same_committed_bridge (entry : unified_cavity) (steps : Fin n → cavity_transition)
    (confined : cavity_confined entry) (observation : unified_cavity → BitVec 64) (held : BitVec 64) :
    let bridge := glean.quantum_return.cavity_word n steps
    glean.quantum_return.observe_return bridge observation entry held =
        (entry, held ^^^ observation (bridge.fwd entry)) ∧
    cavity_confined (bridge.fwd entry) ∧ bridge.rev (bridge.fwd entry) = entry :=
  Glean.MetalPorts.shared_cavity entry n steps confined observation held

#print axioms glass_fits
#print axioms frame_word_fits
#print axioms cell_fits
#print axioms pressure_shape
#print axioms paint_undo
#print axioms sound_undo
#print axioms native_extent
#print axioms same_committed_bridge

end Glean.MetalBridge
