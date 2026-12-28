import Std

/-!
# compound tokens preserve the language

Each declaration expands one variable. The second table spells a compound
token with two or three fresh positions and contracts those positions to the
token. A step may rewrite any occurrence, including one strictly inside a word.

The alphabet distinguishes a syntax variable, a position in a particular
operator, and a terminal token. The proof works before the printer assigns
integer identifiers. It covers empty bodies, repeated tokens and recursion.
-/

namespace Glean.Grammar

variable {A B V T : Type}

structure Rule (A : Type) where
  lhs : List A
  rhs : List A

/-- Finite sequences of contextual rewrites in a table. -/
inductive Derives (rules : List (Rule A)) : List A → List A → Prop where
  | refl (xs) : Derives rules xs xs
  | step {r} (member : r ∈ rules) (left right : List A) :
      Derives rules (left ++ r.lhs ++ right) (left ++ r.rhs ++ right)
  | trans {xs ys zs} : Derives rules xs ys → Derives rules ys zs → Derives rules xs zs

namespace Derives

variable {rules : List (Rule A)} {xs ys : List A}

theorem single {r : Rule A} (member : r ∈ rules) : Derives rules r.lhs r.rhs := by
  simpa using step member [] []

theorem context (d : Derives rules xs ys) (left right : List A) :
    Derives rules (left ++ xs ++ right) (left ++ ys ++ right) := by
  induction d with
  | refl => exact .refl _
  | step member l r =>
      simpa only [List.append_assoc] using step member (left ++ l) (r ++ right)
  | trans _ _ i j => exact .trans i j

/-- A simulation of the rules extends to any finite derivation. -/
theorem transport {target : List (Rule B)} (f : A → List B)
    (simulate : ∀ r ∈ rules, Derives target (r.lhs.flatMap f) (r.rhs.flatMap f))
    (d : Derives rules xs ys) : Derives target (xs.flatMap f) (ys.flatMap f) := by
  induction d with
  | refl => exact .refl _
  | step member left right =>
      simpa only [List.flatMap_append] using
        (simulate _ member).context (left.flatMap f) (right.flatMap f)
  | trans _ _ i j => exact .trans i j

end Derives

inductive Symbol (V T : Type) where
  | var (v : V)
  | tok (t : T)

structure Declaration (V T : Type) where
  name : V
  body : List (Symbol V T)

inductive Tagged (V T : Type) where
  | original (v : V)
  | position (t : T) (index : Nat)

abbrev Marked (V T : Type) := Symbol (Tagged V T) T

inductive Width where
  | two
  | three

structure Scanner (T : Type) where
  compounds : List T
  width : T → Width

def positions (scan : Scanner T) (t : T) : List (Marked V T) :=
  match scan.width t with
  | .two => [.var (.position t 0), .var (.position t 1)]
  | .three => [.var (.position t 0), .var (.position t 1), .var (.position t 2)]

def source (d : Declaration V T) : Rule (Symbol V T) :=
  ⟨[.var d.name], d.body⟩

def contraction (scan : Scanner T) (t : T) : Rule (Marked V T) :=
  ⟨positions scan t, [.tok t]⟩

/-- Only position zero contributes a terminal to the original word. -/
def project : Marked V T → List (Symbol V T)
  | .var (.original v) => [.var v]
  | .var (.position t 0) => [.tok t]
  | .var (.position _ (_ + 1)) => []
  | .tok t => [.tok t]

def embed : Symbol V T → Marked V T
  | .var v => .var (.original v)
  | .tok t => .tok t

theorem project_positions (scan : Scanner T) (t : T) :
    (positions scan t).flatMap project = [Symbol.tok (V := V) t] := by
  unfold positions
  cases scan.width t <;> rfl

theorem project_embed (xs : List (Symbol V T)) :
    (xs.map embed).flatMap project = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [embed, project, ih]

variable [DecidableEq T]

def expand (scan : Scanner T) : Symbol V T → List (Marked V T)
  | .var v => [.var (.original v)]
  | .tok t => if t ∈ scan.compounds then positions scan t else [.tok t]

def expanded (scan : Scanner T) (d : Declaration V T) : Rule (Marked V T) :=
  ⟨[.var (.original d.name)], d.body.flatMap (expand scan)⟩

def unrestricted (scan : Scanner T) (table : List (Declaration V T)) : List (Rule (Marked V T)) :=
  table.map (expanded scan) ++ scan.compounds.map (contraction scan)

theorem project_expand (scan : Scanner T) (xs : List (Symbol V T)) :
    (xs.flatMap (expand scan)).flatMap project = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.flatMap_append, ih]
      cases x with
      | var => rfl
      | tok t =>
          by_cases h : t ∈ scan.compounds
          · simp [expand, h, project_positions]
          · simp [expand, h, project]

variable (scan : Scanner T) (table : List (Declaration V T))

/-- A syntax step projects to its source step. A contraction projects to equality. -/
theorem sound {xs ys : List (Marked V T)} (d : Derives (unrestricted scan table) xs ys) :
    Derives (table.map source) (xs.flatMap project) (ys.flatMap project) := by
  refine Derives.transport project ?_ d
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨decl, hd, rfl⟩ := List.mem_map.mp h
    have step := Derives.single (List.mem_map.mpr ⟨decl, hd, rfl⟩ :
      source decl ∈ table.map source)
    simpa [expanded, source, project_expand, project] using step
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    simp only [contraction, project_positions]
    exact .refl _

/-- Finish the marked positions in a word, from left to right. -/
theorem finish (xs : List (Symbol V T)) :
    Derives (unrestricted scan table) (xs.flatMap (expand scan)) (xs.map embed) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
      have first : Derives (unrestricted scan table) (expand scan x) [embed x] := by
        cases x with
        | var => exact .refl _
        | tok t =>
            by_cases h : t ∈ scan.compounds
            · have member : contraction scan t ∈ unrestricted scan table :=
                List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t, h, rfl⟩))
              simpa [expand, h, embed, contraction] using Derives.single member
            · simp [expand, h, embed]
              exact .refl _
      refine .trans (first.context [] (xs.flatMap (expand scan))) ?_
      simpa using ih.context [embed x] []

/-- Expand every sentential form along the original derivation. -/
theorem simulate {xs ys : List (Symbol V T)} (d : Derives (table.map source) xs ys) :
    Derives (unrestricted scan table) (xs.flatMap (expand scan)) (ys.flatMap (expand scan)) := by
  refine Derives.transport (expand scan) ?_ d
  intro r hr
  obtain ⟨decl, hd, rfl⟩ := List.mem_map.mp hr
  have member : expanded scan decl ∈ unrestricted scan table :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨decl, hd, rfl⟩))
  exact Derives.single member

/-- From any start variable, both tables reach exactly the same unmarked forms. -/
theorem forms (start : V) (xs : List (Symbol V T)) :
    Derives (unrestricted scan table) [.var (.original start)] (xs.map embed) ↔
    Derives (table.map source) [.var start] xs := by
  constructor
  · intro d
    simpa [project_embed, project] using sound scan table d
  · intro d
    exact .trans (simulate scan table d) (finish scan table xs)

/-- Both grammars generate exactly the same terminal token sequences. -/
theorem language (start : V) (tokens : List T) :
    Derives (unrestricted scan table) [.var (.original start)] (tokens.map Symbol.tok) ↔
    Derives (table.map source) [.var start] (tokens.map Symbol.tok) := by
  simpa [List.map_map, Function.comp_def, embed] using
    forms scan table start (tokens.map Symbol.tok)

#print axioms Derives.single
#print axioms Derives.context
#print axioms Derives.transport
#print axioms project_positions
#print axioms project_embed
#print axioms project_expand
#print axioms sound
#print axioms finish
#print axioms simulate
#print axioms forms
#print axioms language

end Glean.Grammar
