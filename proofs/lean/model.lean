import intent_header

/- The executable uses the same transitions as these proofs. The four words
   address a checked frame and report its byte, error and diagnostic counts. -/
namespace Glean
open leanonme.jolt_spec leanonme.cavity_core

abbrev Cursor := unified_cavity
abbrev Address := pass_h_carrier

def origin : Cursor :=
  let z : Address := ⟨0, 0, 0, 0⟩
  ⟨z, .direct_resident, 0, 0, z, z, 0, z, 0, 0, 0, 0, 0⟩

def move (a b : Address) : cavity_transition :=
  let delta := pass_h_involution a b
  coupled_cavity_transition delta delta (b.w2.toNat - (a.w2.toNat : Int)) 1 1

theorem origin_confined : cavity_confined origin := by
  exact ⟨rfl, rfl, rfl⟩

theorem follow (s : Cursor) (b : Address) :
    ((move s.particle b).fwd s).particle = b := by
  show pass_h_involution s.particle (pass_h_involution s.particle b) = b
  have h : pass_h_involution s.particle (pass_h_involution s.particle b) =
      pass_h_involution (pass_h_involution b s.particle) s.particle := by
    simp only [pass_h_involution, UInt32.xor_comm]
  exact h.trans (pass_h_involution_exact b s.particle)

theorem forward_backward (a b : Address) (s : Cursor) :
    (move a b).rev ((move a b).fwd s) = s := (move a b).h_left_inv s

theorem backward_forward (a b : Address) (s : Cursor) :
    (move a b).fwd ((move a b).rev s) = s := (move a b).h_right_inv s

theorem confined (s : Cursor) (b : Address) (h : cavity_confined s) :
    cavity_confined ((move s.particle b).fwd s) :=
  (move s.particle b).h_preserves_confinement s h

def advance (s : Cursor) (xs : List Address) : Cursor :=
  xs.foldl (fun c b => (move c.particle b).fwd c) s

def rewind (s : Cursor) (xs : List Address) : Cursor → Cursor :=
  match xs with
  | [] => id
  | b :: bs => (move s.particle b).rev ∘ rewind ((move s.particle b).fwd s) bs

theorem rewind_path (s : Cursor) (xs : List Address) :
    rewind s xs (advance s xs) = s := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    change (move s.particle b).rev (rewind _ bs (advance _ bs)) = s
    rw [ih, forward_backward]

theorem path_confined (s : Cursor) (xs : List Address) (h : cavity_confined s) :
    cavity_confined (advance s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons b bs ih => exact ih _ (confined s b h)

theorem select_frame {α : Type} (frames : Array α) (s : Cursor) (b : Address) :
    frames[((move s.particle b).fwd s).particle.w0.toNat]? = frames[b.w0.toNat]? := by
  rw [follow]

#print axioms origin_confined
#print axioms follow
#print axioms forward_backward
#print axioms backward_forward
#print axioms confined
#print axioms rewind_path
#print axioms path_confined
#print axioms select_frame
/-- A slot holds only a post-import header. Lookup uses the complete source
    prefix, including comments, so source positions in the header agree. -/
def selectHeader {α : Type} (key : String) : List (String × α) → Option (String × α)
  | [] => none
  | entry :: rest =>
    if entry.1 = key then some entry else selectHeader key rest

theorem header_exact {α : Type} (key : String) (slots : List (String × α))
    (entry : String × α) (hit : selectHeader key slots = some entry) :
    entry ∈ slots ∧ entry.1 = key := by
  induction slots with
  | nil => simp [selectHeader] at hit
  | cons h t ih =>
    simp only [selectHeader] at hit
    split at hit
    · rename_i eq
      have hx := Option.some.inj hit
      subst entry
      exact ⟨List.mem_cons_self, eq⟩
    · have ht := ih hit
      exact ⟨List.mem_cons_of_mem _ ht.1, ht.2⟩

#print axioms header_exact

end Glean
