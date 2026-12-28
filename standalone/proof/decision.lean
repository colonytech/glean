import cavity_core

namespace glean.decision
open leanonme.cavity_core

structure input where
  parse : Nat
  scope : Nat
  effects : Nat
  binding : Nat
  arity : Nat
  journeys : Nat

def static_errors (a : input) : Nat := a.parse + a.scope + a.effects
def errors (a : input) (execute : Bool) : Nat :=
  static_errors a + if execute then a.binding + a.arity + (if a.journeys = 0 then 1 else 0) else 0

theorem checked (a : input) : errors a false = 0 ↔
    a.parse = 0 ∧ a.scope = 0 ∧ a.effects = 0 := by
  simp [errors, static_errors, and_assoc]

theorem executable (a : input) : errors a true = 0 ↔
    errors a false = 0 ∧ a.binding = 0 ∧ a.arity = 0 ∧ a.journeys > 0 := by
  simp [errors, and_assoc, Nat.pos_iff_ne_zero]

theorem no_bypass (a : input) (h : static_errors a > 0) (execute : Bool) :
    errors a execute ≠ 0 := by unfold errors; omega

def observe (n : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ 0 n 0

theorem decision_visible (s : unified_cavity) (h : cavity_confined s) (a : input) (b : Bool) :
    let t := observe (errors a b)
    ((t.fwd s).signed_phase = s.signed_phase ↔ errors a b = 0) ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s := by
  intro t
  refine ⟨?_, t.h_preserves_confinement s h, t.h_left_inv s⟩
  change s.signed_phase + (errors a b : Int) = s.signed_phase ↔ _
  omega

def binds (boundary first last : Nat) := first < boundary ∧ boundary ≤ last

theorem earlier_only (boundary first last : Nat) (e : first ≥ boundary) :
    ¬binds boundary first last := by unfold binds; omega

def adjacent (start width next : Nat) := start + width = next
theorem space (i n gap : Nat) (g : 0 < gap) :
    ¬adjacent i n (i+n+gap) := by unfold adjacent; omega

def select (n : Nat) := max 1 ((n + 67108863) / 67108864)

theorem stride (n : Nat) :
    n ≤ select n * 67108864 ∧ 67108864 ≤ select n * 67108864 := by
  unfold select
  omega

theorem scaled (n : Nat) : (select n * 2) * 4294967296 = select n * 67108864 * 128 := by
  omega

def target (pc skip : Int) (p : Bool) := if p then pc + 2 else pc + 1 + skip
theorem branch (pc dest : Int) (p : Bool) :
    target pc (dest - (pc+1)) p = if p then pc+2 else dest := by
  unfold target
  split <;> omega

theorem address (pc dest : Int) : pc + 4 * (dest - pc) / 4 = dest := by omega

#print axioms checked
#print axioms executable
#print axioms no_bypass
#print axioms decision_visible
#print axioms earlier_only
#print axioms space
#print axioms stride
#print axioms scaled
#print axioms branch
#print axioms address
end glean.decision
