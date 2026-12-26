import quantum_boundary

namespace Glean.MetalStack

theorem stack_room :
    0x40080000 + 2 * 1024 * 1024 + 16 * 1024 * 1024 + 16 * 1024 * 1024 <
      (0x48000000 : Nat) := by decide

theorem lease_inside (bottom top used : Nat) (inside : bottom + 65536 + used ≤ top) :
    bottom < top - used ∧ bottom + 65536 ≤ top - used ∧ top - used ≤ top := by omega

#print axioms stack_room
#print axioms lease_inside

end Glean.MetalStack
