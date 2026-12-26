import model

namespace Glean.WindowsStack

open leanonme.cavity_core

/-- the host needs this native stack reserve below the live machine frames. -/
def guard (room : Nat) : Nat := if room ≥ 4194304 then 1048576 else room / 4

theorem guard_le (room : Nat) : guard room ≤ room := by
  unfold guard
  split <;> omega

def candidate (lower upper : Nat) : Nat := lower + guard (upper - lower)

def frame_limit (lower upper current : Nat) : Option Nat :=
  if lower ≤ current ∧ current < upper ∧ candidate lower upper ≤ current
    then some (candidate lower upper) else none

theorem candidate_in_stack (lower upper : Nat) (ordered : lower ≤ upper) :
    lower ≤ candidate lower upper ∧ candidate lower upper ≤ upper := by
  have reserve := guard_le (upper - lower)
  unfold candidate
  omega

theorem candidate_fits_word (lower upper : Nat) (ordered : lower ≤ upper)
    (bounded : upper < 2 ^ 64) : candidate lower upper < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (candidate_in_stack lower upper ordered).2 bounded

theorem admitted_bounds (lower upper current floor : Nat) (admitted : frame_limit lower upper current = some floor) :
    lower ≤ floor ∧ floor ≤ current ∧ current < upper := by
  unfold frame_limit at admitted
  split at admitted
  · rename_i bounds
    have selected := Option.some.inj admitted
    subst floor
    have room := candidate_in_stack lower upper (by omega)
    exact ⟨room.1, bounds.2.2, bounds.2.1⟩
  · contradiction

theorem admitted_frame (lower upper current floor frame : Nat)
    (admitted : frame_limit lower upper current = some floor) (above_floor : floor ≤ frame)
    (under_current : frame ≤ current) : lower ≤ frame ∧ frame < upper := by
  have bounds := admitted_bounds lower upper current floor admitted
  omega

/-- the host admits the existing transition without adding stack data to the cavity. -/
def run (lower upper current : Nat) (path : cavity_transition) (entry : unified_cavity) : Option unified_cavity :=
  (frame_limit lower upper current).map (fun _ => path.fwd entry)

theorem confined_run (lower upper current floor : Nat) (path : cavity_transition) (entry : unified_cavity)
    (admitted : frame_limit lower upper current = some floor) :
    run lower upper current path entry = some (path.fwd entry) ∧
      path.rev (path.fwd entry) = entry ∧
      (cavity_confined entry → cavity_confined (path.fwd entry)) := by
  refine ⟨?_, path.h_left_inv entry, path.h_preserves_confinement entry⟩
  simp [run, admitted]

theorem rejected_run (lower upper current : Nat) (path : cavity_transition) (entry : unified_cavity)
    (rejected : frame_limit lower upper current = none) : run lower upper current path entry = none := by
  simp [run, rejected]

#print axioms guard_le
#print axioms candidate_fits_word
#print axioms admitted_frame
#print axioms confined_run
#print axioms rejected_run

end Glean.WindowsStack
