import quantum_boundary

namespace Glean.LinuxSound

open leanonme.cavity_core

def sampleOffset (frame : Nat) (channel : Fin 2) : Nat := 4 * frame + 2 * channel.val

theorem exact_sample_bytes (sample : BitVec 16) :
    sample.extractLsb' 8 8 ++ sample.extractLsb' 0 8 = sample :=
  BitVec.extractLsb'_append_extractLsb'

theorem interleaved_bounds (frames frame : Nat) (channel : Fin 2) (inside : frame < frames) :
    sampleOffset frame channel + 2 ≤ 4 * frames := by
  have channelFits := channel.isLt
  simp [sampleOffset]
  omega

theorem submit_prefix (total sent frames : Nat) (sentFits : sent ≤ total)
    (partFits : frames ≤ total - sent) :
    sent + frames ≤ total ∧ (sent + frames) * 4 = sent * 4 + frames * 4 := by
  omega

theorem native_pcm_keeps_cavity
    (step : cavity_transition) (entry : unified_cavity) (confined : cavity_confined entry)
    (sample : unified_cavity → BitVec 16) (held : BitVec 16) :
    glean.quantum_return.observe_return step sample entry held =
      (entry, held ^^^ sample (step.fwd entry)) ∧
    cavity_confined (step.fwd entry) ∧ step.rev (step.fwd entry) = entry := by
  exact ⟨glean.quantum_return.observe_return_exact step sample entry held,
    step.h_preserves_confinement entry confined, step.h_left_inv entry⟩

#print axioms exact_sample_bytes
#print axioms interleaved_bounds
#print axioms submit_prefix
#print axioms native_pcm_keeps_cavity

end Glean.LinuxSound
