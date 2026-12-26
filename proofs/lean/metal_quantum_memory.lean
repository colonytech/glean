import quantum_boundary

namespace Glean.MetalQuantumMemory

theorem board_bound :
    0x40080000 + 16 * 1024 * 1024 + 768 * 1024 * 1024 + 16 * 1024 * 1024 <
      (0x80000000 : Nat) := by decide

theorem blocks_do_not_overlap (used size limit : Nat)
    (room : ((used + 15) / 16) * 16 + 16 + size ≤ limit) :
    let start := ((used + 15) / 16) * 16
    used ≤ start ∧ start % 16 = 0 ∧ start + 16 + size ≤ limit := by
  dsimp
  omega

#print axioms board_bound
#print axioms blocks_do_not_overlap

end Glean.MetalQuantumMemory
