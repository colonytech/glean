import quantum_index

namespace Glean.SaidSection

open leanonme.cavity_core Glean.Quantum.NatLimbs

abbrev Bytes := List UInt8

def magic : Bytes := [103, 108, 101, 97, 110, 45, 118, 50]

def frame (payload : Bytes) : Bytes := magic ++ payload ++ [0]

def load (raw : Bytes) : Option Bytes :=
  let body := raw.drop 8
  let payload := body.dropLast
  if raw.take 8 ≠ magic ∨ body.getLast? ≠ some 0 ∨ payload.isEmpty ∨ payload.contains 0
  then none else some payload

private theorem frame_magic (payload : Bytes) : (frame payload).take 8 = magic := by rfl

private theorem frame_body (payload : Bytes) : (frame payload).drop 8 = payload ++ [0] := by rfl

theorem exact_payload (payload : Bytes) (nonempty : payload ≠ []) (clean : payload.contains 0 = false) :
    load (frame payload) = some payload := by
  have without_zero : 0 ∉ payload := by simpa using clean
  simp [load, frame_magic, frame_body, nonempty, without_zero]

theorem empty_refused : load (frame []) = none := by decide

theorem embedded_zero_refused (payload : Bytes) (zero : payload.contains 0 = true) :
    load (frame payload) = none := by
  have found : 0 ∈ payload := by simpa using zero
  simp [load, frame_magic, frame_body, found]

theorem missing_terminator_refused (raw : Bytes) (invalid : (raw.drop 8).getLast? ≠ some 0) :
    load raw = none := by simp [load, invalid]

theorem wrong_prefix_refused (raw : Bytes) (invalid : raw.take 8 ≠ magic) :
    load raw = none := by simp [load, invalid]

theorem payload_extent (payload : Bytes) : (frame payload).length = payload.length + 9 := by
  simp [frame, magic]

/-- an immutable source byte read through the actual coupled cavity leaves the entry intact. -/
theorem checked_cavity_read (payload : Bytes) (nonempty : payload ≠ []) (clean : payload.contains 0 = false)
    (index : Nat) (entry : unified_cavity) :
    let byte := (payload[index]?).getD 0
    ∃ transition : cavity_transition,
      load (frame payload) = some payload ∧
      let moved := transition.fwd entry
      moved.particle.w0.toNat + 2 ^ 32 * moved.particle.w1.toNat = byte.toNat ∧
        transition.rev moved = entry ∧
        (cavity_confined entry → cavity_confined moved) := by
  dsimp only
  let byte := (payload[index]?).getD 0
  let selected := read (encode byte.toNat) 0
  let target : Glean.Address := ⟨UInt32.ofNat selected.toNat, UInt32.ofNat (selected.toNat / 2 ^ 32), 0, 0⟩
  have readback := cavity_limb_read byte.toNat 0 entry
  refine ⟨Glean.move entry.particle target, exact_payload payload nonempty clean, ?_, readback.2.1, readback.2.2⟩
  have result := readback.1
  change ((Glean.move entry.particle target).fwd entry).particle.w0.toNat +
    2 ^ 32 * ((Glean.move entry.particle target).fwd entry).particle.w1.toNat =
      byte.toNat / base ^ 0 % base at result
  have within : byte.toNat < base := Nat.lt_trans byte.toFin.isLt (by decide)
  simpa only [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt within] using result

#print axioms exact_payload
#print axioms empty_refused
#print axioms embedded_zero_refused
#print axioms missing_terminator_refused
#print axioms wrong_prefix_refused
#print axioms payload_extent
#print axioms checked_cavity_read

end Glean.SaidSection
