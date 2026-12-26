import quantum_boundary

namespace Glean.MetalLargeArena

theorem physical_room :
    0x40080000 + 2 * 1024 * 1024 + 96 * 1024 * 1024 + 2 * 1024 * 1024 <
      (0x48000000 : Nat) := by decide

theorem lease_inside (used width limit : Nat)
    (inside : (used + 15) / 16 * 16 + 16 + width ≤ limit) :
    let begin := (used + 15) / 16 * 16
    used ≤ begin ∧ begin % 16 = 0 ∧ begin + 16 + width ≤ limit := by
  dsimp
  omega

#print axioms physical_room
#print axioms lease_inside

end Glean.MetalLargeArena
