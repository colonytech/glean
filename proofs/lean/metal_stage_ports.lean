import metal_ports

namespace Glean.MetalStagePorts

open leanonme.cavity_core

def stockGlass (x y : Nat) : Glean.MetalTouch.Pointer :=
  Glean.MetalTouch.press x y 128 72

theorem stock_glass_fits (x y : Nat) (rx : x < 32768) (ry : y < 32768) :
    (stockGlass x y).x / 256 < 128 ∧ (stockGlass x y).y / 256 < 72 := by
  exact ⟨Glean.MetalTouch.pixel_inside x 128 rx (by decide),
    Glean.MetalTouch.pixel_inside y 72 ry (by decide)⟩

theorem fixture_glass :
    stockGlass 10000 20000 = ⟨10000,11250,1,true⟩ ∧
    10000 / 256 = 39 ∧ 11250 / 256 = 43 := by decide

def seekIndex (desired : Int) : Option Int :=
  if desired < 0 then none else some (min desired (1 - 1))

theorem held_plane (desired : Int) (pos : 0 ≤ desired) :
    seekIndex desired = some 0 := by
  simp [seekIndex, Int.not_lt.mpr pos, Int.min_eq_right pos]

theorem initial_plane : seekIndex (-1) = none := by decide

def ink (y x : Nat) : BitVec 32 :=
  if y = 43 ∧ x = 39 then 1023 else 0

def leave (light : Nat → Nat → BitVec 32) (y x : Nat) : BitVec 32 :=
  light y x ^^^ ink y x

theorem leave_inverse (light : Nat → Nat → BitVec 32) : leave (leave light) = light := by
  funext y x
  simp [leave, BitVec.xor_assoc]

def stagePulse (t k : Nat) : BitVec 16 :=
  BitVec.ofInt 16 (if ((t * 800 + k) / (24 + 43)) % 2 = 1 then 1200 else -1200)

theorem sing_undo (initial : BitVec 16) (t k : Nat) :
    initial + stagePulse t k - stagePulse t k = initial ∧
    initial - stagePulse t k + stagePulse t k = initial := by
  exact ⟨BitVec.add_sub_cancel _ _, BitVec.sub_add_cancel _ _⟩

theorem report_recycle (round : Nat) : (round + 16) % 16 = round % 16 := by omega

theorem grounded_extent :
    2 * 48 = 96 ∧ 96 - 1 = 95 ∧ 95 * 4 = 380 ∧
    380 + 16 < 65536 ∧ 96 < 65536 ∧
    128 * 72 * 4 * 96 = 3538944 ∧ 800 * 2 * 2 * 96 = 307200 ∧
    48 * 5 + 1 = 241 ∧ (241 + 48 * 2) * 2 * 8 = 5392 := by decide

theorem same_committed_stage (entry : unified_cavity) (steps : Fin n → cavity_transition)
    (confined : cavity_confined entry) (observation : unified_cavity → BitVec 64) (held : BitVec 64) :
    let stage := glean.quantum_return.cavity_word n steps
    glean.quantum_return.observe_return stage observation entry held =
        (entry, held ^^^ observation (stage.fwd entry)) ∧
    cavity_confined (stage.fwd entry) ∧ stage.rev (stage.fwd entry) = entry :=
  Glean.MetalPorts.shared_cavity entry n steps confined observation held

#print axioms stock_glass_fits
#print axioms fixture_glass
#print axioms held_plane
#print axioms initial_plane
#print axioms leave_inverse
#print axioms sing_undo
#print axioms report_recycle
#print axioms grounded_extent
#print axioms same_committed_stage

end Glean.MetalStagePorts
