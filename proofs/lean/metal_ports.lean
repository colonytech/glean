import metal_light
import metal_touch
import metal_sound

namespace Glean.MetalPorts

open leanonme.cavity_core

abbrev Glass := Glean.MetalTouch.Pointer
abbrev Light := Nat → Nat → BitVec 32
abbrev Sound := Nat → Fin 2 → BitVec 16

def held (x y : Nat) : Glass := Glean.MetalTouch.press x y 64 48

def leftSample (p : Glass) (frame : Nat) : Int :=
  ((Int.ofNat frame * 97 + Int.ofNat p.x) % 257 - 128) * 96

def rightSample (p : Glass) (frame : Nat) : Int :=
  ((Int.ofNat frame * 53 + 19 + Int.ofNat p.y) % 263 - 131) * 80

theorem sample_bounds (p : Glass) (frame : Nat) :
    -32768 ≤ leftSample p frame ∧ leftSample p frame < 32768 ∧
    -32768 ≤ rightSample p frame ∧ rightSample p frame < 32768 := by
  unfold leftSample rightSample
  omega

def word (p : Glass) (frame : Nat) (channel : Fin 2) : BitVec 16 :=
  BitVec.ofInt 16 (if p.down then
    if channel = 0 then leftSample p frame else rightSample p frame
    else 0)

def forwards (p : Glass) (light : Light) (sound : Sound) : Light × Sound :=
  (Glean.MetalTouch.dab p light, fun frame channel => sound frame channel + word p frame channel)

def backwards (p : Glass) (light : Light) (sound : Sound) : Light × Sound :=
  (Glean.MetalTouch.dab p light, fun frame channel => sound frame channel - word p frame channel)

theorem outputs_return (p : Glass) (light : Light) (sound : Sound) :
    let after := forwards p light sound
    backwards p after.1 after.2 = (light,sound) := by
  apply Prod.ext
  · exact Glean.MetalTouch.dab_inverts p light
  · funext frame channel
    exact BitVec.add_sub_cancel _ _

def usbGlass : Option Glass := none

def route (x y : Nat) (light : Light) (sound : Sound) :=
  let glass := held x y
  let litSound := forwards glass light sound
  let returnPorts := (litSound.1, litSound.2)
  let final := backwards glass litSound.1 litSound.2
  (litSound, returnPorts, (usbGlass,final))

theorem same_observations_and_return (x y : Nat) (light : Light) (sound : Sound) :
    let result := route x y light sound
    result.1 = result.2.1 ∧ result.2.2 = (none,(light,sound)) := by
  exact ⟨rfl, congrArg (fun ports => (none,ports)) (outputs_return (held x y) light sound)⟩

theorem real_input_ports (x y : Nat) (rx : x < 32768) (ry : y < 32768) :
    (held x y).x / 256 < 64 ∧ (held x y).y / 256 < 48 := by
  exact ⟨Glean.MetalTouch.pixel_inside x 64 rx (by decide),
    Glean.MetalTouch.pixel_inside y 48 ry (by decide)⟩

theorem fixture_samples :
    held 10000 20000 = ⟨5000, 7500, 1, true⟩ ∧
    held 24000 6000 = ⟨12000, 2250, 1, true⟩ ∧
    leftSample (held 10000 20000) 0 = -1056 ∧
    leftSample (held 24000 6000) 0 = 4800 := by decide

theorem crossing_layout :
    2 * (64 * 48 * 4) = 24576 ∧ 2 * (800 * 2 * 2) = 6400 ∧
    (3 + 3) * 8 = 48 := by decide

theorem shared_cavity (entry : unified_cavity) (n : Nat) (steps : Fin n → cavity_transition)
    (confined : cavity_confined entry) (readPorts : unified_cavity → BitVec 64) (held : BitVec 64) :
    let joined := glean.quantum_return.cavity_word n steps
    glean.quantum_return.observe_return joined readPorts entry held =
      (entry, held ^^^ readPorts (joined.fwd entry)) ∧
    cavity_confined (joined.fwd entry) ∧
    joined.rev (joined.fwd entry) = entry := by
  exact ⟨glean.quantum_return.observe_return_exact _ _ _ _,
    glean.quantum_return.cavity_word_confined n steps entry confined,
    glean.quantum_return.cavity_word_forward_backward n steps entry⟩

#print axioms sample_bounds
#print axioms outputs_return
#print axioms same_observations_and_return
#print axioms real_input_ports
#print axioms fixture_samples
#print axioms crossing_layout
#print axioms shared_cavity

end Glean.MetalPorts
