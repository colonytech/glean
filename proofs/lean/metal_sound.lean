import quantum_boundary

namespace Glean.MetalSound

open leanonme.cavity_core

def leftPulse (frame : Nat) : Int := ((Int.ofNat frame * 97 % 257) - 128) * 96

def rightPulse (frame : Nat) : Int := (((Int.ofNat frame * 53 + 19) % 263) - 131) * 80

theorem pulse_range (frame : Nat) :
    -32768 ≤ leftPulse frame ∧ leftPulse frame < 32768 ∧
    -32768 ≤ rightPulse frame ∧ rightPulse frame < 32768 := by
  unfold leftPulse rightPulse
  omega

def pulse (frame : Nat) (channel : Fin 2) : BitVec 16 :=
  BitVec.ofInt 16 (if channel = 0 then leftPulse frame else rightPulse frame)

def addBand (prior : Nat → Fin 2 → BitVec 16) (frame : Nat) (channel : Fin 2) : BitVec 16 :=
  prior frame channel + pulse frame channel

def subtractBand (prior : Nat → Fin 2 → BitVec 16) (frame : Nat) (channel : Fin 2) : BitVec 16 :=
  prior frame channel - pulse frame channel

theorem band_inverse (prior : Nat → Fin 2 → BitVec 16) :
    subtractBand (addBand prior) = prior ∧ addBand (subtractBand prior) = prior := by
  constructor <;> funext frame channel
  · exact BitVec.add_sub_cancel _ _
  · exact BitVec.sub_add_cancel _ _

def silent (_frame : Nat) (_channel : Fin 2) : BitVec 16 := 0

def crossings (frame : Nat) (channel : Fin 2) : List (BitVec 16) :=
  [silent frame channel, addBand silent frame channel,
    addBand silent frame channel, subtractBand (addBand silent) frame channel]

theorem crossings_exact (frame : Nat) (channel : Fin 2) :
    crossings frame channel = [0, pulse frame channel, pulse frame channel, 0] := by
  simp [crossings, addBand, subtractBand, silent]

theorem pcm_little_endian (sample : BitVec 16) :
    sample.extractLsb' 8 8 ++ sample.extractLsb' 0 8 = sample := by
  exact BitVec.extractLsb'_append_extractLsb'

def stereoOffset (frame : Nat) (channel : Fin 2) : Nat := 4 * frame + 2 * channel.val

theorem stereo_layout (count frame : Nat) (channel : Fin 2) (inside : frame < count) :
    stereoOffset frame channel + 2 ≤ 4 * count := by
  have lane := channel.isLt
  unfold stereoOffset
  omega

theorem board_periods :
    800 * 2 * 2 = 3200 ∧ 4 * 3200 = 12800 ∧ 12800 % 3200 = 0 ∧
    5 * 4 + 4 = 24 ∧ 2 * 4 = 8 := by decide

def drainTicks (frequency : Nat) : Nat := frequency / 12 + 1

theorem drain_spans_period (frequency : Nat) :
    frequency * 800 ≤ drainTicks frequency * 48000 := by
  unfold drainTicks
  omega

theorem counter_elapsed (entry elapsed : BitVec 64) :
    (entry + elapsed) - entry = elapsed := by
  rw [BitVec.add_comm entry elapsed]
  exact BitVec.add_sub_cancel _ _

theorem cavity_sound (entry : unified_cavity) (step : cavity_transition)
    (confined : cavity_confined entry) (sound : unified_cavity → BitVec 16) (held : BitVec 16) :
    glean.quantum_return.observe_return step sound entry held =
      (entry, held ^^^ sound (step.fwd entry)) ∧
    cavity_confined (step.fwd entry) ∧ step.rev (step.fwd entry) = entry := by
  exact ⟨glean.quantum_return.observe_return_exact step sound entry held,
    step.h_preserves_confinement entry confined, step.h_left_inv entry⟩

#print axioms pulse_range
#print axioms band_inverse
#print axioms crossings_exact
#print axioms pcm_little_endian
#print axioms stereo_layout
#print axioms board_periods
#print axioms drain_spans_period
#print axioms counter_elapsed
#print axioms cavity_sound

end Glean.MetalSound
