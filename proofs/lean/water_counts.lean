import model

namespace water

/-- two public writes each receive the names of both predecessor values. -/
def write_names : Nat → Nat × Nat
  | 0 => (1, 1)
  | t + 1 =>
    let earlier := write_names t
    (earlier.1 + earlier.2, earlier.1 + earlier.2)

theorem write_capacity (t : Nat) :
    write_names t = (2 ^ t, 2 ^ t) ∧ (write_names t).1 + (write_names t).2 = 2 ^ (t + 1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have current : write_names (t + 1) = (2 ^ (t + 1), 2 ^ (t + 1)) := by
      simp [write_names, ih.2]
    exact ⟨current, by rw [current, Nat.pow_succ]; omega⟩

/-- the reset names for zero include both prior values, and wait keeps the names for one. -/
def reset_wait_names : Nat → Nat × Nat
  | 0 => (1, 1)
  | t + 1 =>
    let earlier := reset_wait_names t
    (earlier.1 + earlier.2, earlier.2)

theorem reset_wait_capacity (t : Nat) : reset_wait_names t = (t + 1, 1) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [reset_wait_names, ih, Nat.add_assoc]

#print axioms write_capacity
#print axioms reset_wait_capacity

end water
