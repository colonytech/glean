import cavity_core

/-!
static production audit. an identifier occurrence alone carries no weight.
only declarations from the production tree contribute to the call graph.
this model distinguishes static reachability from runtime ablation.
-/
namespace glean.audit
open leanonme.cavity_core

-- the scanner classifies delimiters in their current lexical context.
-- a line comment ends at newline, a quoted escape consumes one character,
-- and a nested block can only return to text at the outermost close.
inductive mode where
  | text | line | quoted | escape | block (inner : Nat)
  deriving DecidableEq

inductive mark where
  | ordinary | newline | startline | quote | slash | push | pop

def step : mode → mark → mode
  | .text, .startline => .line
  | .text, .quote => .quoted
  | .text, .push => .block 0
  | .line, .newline => .text
  | .quoted, .slash => .escape
  | .quoted, .quote => .text
  | .escape, _ => .quoted
  | .block n, .push => .block (n+1)
  | .block 0, .pop => .text
  | .block (n+1), .pop => .block n
  | s, _ => s

def visible (s : mode) := decide (s = .text)

theorem ignored (n : Nat) (m : mark) :
    visible (.block n) = false ∧ visible .line = false ∧
    visible .quoted = false ∧ visible .escape = false ∧
    step .escape m = .quoted ∧ step (.block (n+1)) .pop = .block n ∧
    step (.block n) .push = .block (n+1) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def close (s : mode) : Nat → mode
  | 0 => s
  | n+1 => step (close s n) .pop

theorem nesting (inner closes : Nat) (h : closes ≤ inner) :
    close (.block inner) closes = .block (inner - closes) := by
  induction closes with
  | zero => rfl
  | succ k ih =>
    rw [close, ih (by omega), show inner - k = inner - (k+1) + 1 by omega]
    rfl

theorem final_close (n : Nat) : close (.block n) (n+1) = .text := by
  rw [close, nesting n n (Nat.le_refl n), Nat.sub_self]
  rfl

-- both searches use the same least closure. from entry points edges
-- point to callees. from local effects, reverse edges point to callers.
abbrev nodes := Nat → Prop
abbrev edges := Nat → Nat → Prop

inductive path (roots : nodes) (edge : edges) : Nat → Prop where
  | start {i} : roots i → path roots edge i
  | follow {i j} : path roots edge i → edge i j → path roots edge j

variable {roots reached : nodes} {edge : edges}

theorem closed_search (seeds : ∀ i, roots i → reached i)
    (closed : ∀ i j, reached i → edge i j → reached j)
    (sound : ∀ i, reached i → path roots edge i) (k : Nat) :
    reached k ↔ path roots edge k := by
  refine ⟨sound k, ?_⟩
  intro p
  induction p with
  | start h => exact seeds _ h
  | follow _ e ih => exact closed _ _ ih e

theorem expand (sound : ∀ i, reached i → path roots edge i)
    (i j : Nat) (seen : reached i) (arc : edge i j) (k : Nat)
    (h : reached k ∨ k = j) : path roots edge k := by
  rcases h with old | rfl
  · exact sound k old
  · exact .follow (sound _ seen) arc

-- an isolated component cannot satisfy a required entry path. taking
-- reversed edges proves that a call cycle without an effect cannot pass.
theorem detached (component : nodes)
    (no_seed : ∀ i, roots i → ¬ component i)
    (no_in : ∀ i j, edge i j → component j → component i) (k : Nat)
    (member : component k) : ¬ path roots edge k := by
  intro p
  induction p with
  | start h => exact no_seed _ h member
  | follow _ e ih => exact ih (no_in _ _ e member)

-- each named obligation has a required file and declaration identity.
-- discovery has already excluded comments, quotes, symlinks and tests.
structure check where
  file : Nat
  expected : Nat
  found_file : Nat
  declaration : Nat
  occurrences : Nat
  from_entry : Bool
  has_effect : Bool

def check_ok (c : check) :=
  (c.file == c.found_file) && (c.expected == c.declaration) &&
  (c.occurrences == 1) && c.from_entry && c.has_effect

theorem exact_member (c : check) :
    check_ok c = true ↔
      c.file = c.found_file ∧ c.expected = c.declaration ∧ c.occurrences = 1 ∧
      c.from_entry = true ∧ c.has_effect = true := by
  simp [check_ok, and_assoc]

variable (required : Nat → check)

def failures : Nat → Nat
  | 0 => 0
  | k+1 => failures k + if check_ok (required k) then 0 else 1

theorem complete (n : Nat) : failures required n = 0 ↔ ∀ i < n, check_ok (required i) = true := by
  induction n with
  | zero => simp [failures]
  | succ k ih =>
    rw [failures, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨prev, last⟩ i hi
      by_cases he : i = k
      · subst i
        split at last
        · assumption
        · contradiction
      · exact prev i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), by simp [h k (by omega)]⟩

def inspect (n : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ 0 (failures required n) 0

theorem observed (n : Nat) (s : unified_cavity) (hc : cavity_confined s) :
    let t := inspect required n
    ((t.fwd s).signed_phase = s.signed_phase ↔ ∀ i < n, check_ok (required i) = true) ∧
    cavity_confined (t.fwd s) ∧ (t.fwd s).exterior_history_bytes = 0 ∧
    t.rev (t.fwd s) = s := by
  intro t
  have h := t.h_preserves_confinement s hc
  refine ⟨?_, h, h.2.2, t.h_left_inv s⟩
  change s.signed_phase + (failures required n : Int) = s.signed_phase ↔ _
  rw [← complete]
  omega

theorem stripped (n i : Nat) (s : unified_cavity) (hc : cavity_confined s)
    (hi : i < n)
    (fault : (required i).occurrences ≠ 1 ∨ (required i).from_entry = false ∨
             (required i).has_effect = false) :
    ((inspect required n).fwd s).signed_phase ≠ s.signed_phase := by
  intro eq
  have h := (exact_member _).mp ((observed required n s hc).1.mp eq i hi)
  rcases fault with hm | hm | hm <;> simp_all

#print axioms ignored
#print axioms nesting
#print axioms final_close
#print axioms closed_search
#print axioms expand
#print axioms detached
#print axioms exact_member
#print axioms complete
#print axioms observed
#print axioms stripped

end glean.audit
