import cavity_core

/-!
declaration order includes imports. the physical token array places
the imported declarations after the local source. the source semantics
put the imported declarations first.
-/
namespace glean.worlds
open leanonme.cavity_core

def position (limit count i : Nat) :=
  if i < limit then count + i else i

def earlier (limit decl use : Nat) :=
  if decl < limit then use < limit ∧ decl < use
  else use < limit ∨ decl < use

theorem order (limit count decl use : Nat) (hd : decl < count) (hu : use < count) :
    earlier limit decl use ↔ position limit count decl < position limit count use := by
  unfold earlier position
  split <;> split <;> omega

def faults (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => faults p n + if p n then 1 else 0

theorem exhaustive (p : Nat → Bool) (n : Nat) :
    faults p n = 0 ↔ ∀ i < n, p i = false := by
  induction n with
  | zero => simp [faults]
  | succ n ih =>
    have h : (∀ i < n+1, p i = false) ↔ (∀ i < n, p i = false) ∧ p n = false := by
      constructor
      · intro hv
        exact ⟨fun i hi => hv i (by omega),hv n (by omega)⟩
      · rintro ⟨hv,hn⟩ i hi
        by_cases ie : i = n
        · rwa [ie]
        · exact hv i (by omega)
    simp [faults, ih, h]

structure field where
  key : Nat
  nest : Bool
  width : Nat
  unsigned : Bool

def conflict (a b : field) :=
  a.nest && b.nest && a.key == b.key && (a.width != b.width || a.unsigned != b.unsigned)

theorem agreement (f : Nat → field) (n : Nat) :
    faults (fun i => faults (fun j => conflict (f i) (f j)) i != 0) n = 0 ↔
    ∀ i < n, ∀ j < i, (f i).nest = true → (f j).nest = true → (f i).key = (f j).key →
      (f i).width = (f j).width ∧ (f i).unsigned = (f j).unsigned := by
  simp [exhaustive, conflict, and_imp]

def requires_laid (nested : Bool) (reaches laid : Nat) :=
  (nested || reaches != 0) && laid == 0

theorem anchor (nested : Bool) (reaches laid : Nat) :
    requires_laid nested reaches laid = false ↔
      ((nested = true ∨ reaches ≠ 0) → 0 < laid) := by
  cases nested <;> simp [requires_laid] <;> omega

-- a cursor arithmetic check uses the remaining room, preventing a
-- wrapped product from looking like a small field.
theorem room (used width extent budget : Nat) (hw : width > 0) :
    used ≤ budget ∧ extent ≤ (budget-used) / width ↔ used + extent * width ≤ budget := by
  rw [Nat.le_div_iff_mul_le hw]
  omega

-- a port has exactly one owner. every use must see that declaration.
theorem crossing (limit n owner use : Nat) (ho : owner < n) (hu : use < n)
    (bound : Bool) :
    (bound = true ∧ earlier limit owner use) ↔
    bound = true ∧ position limit n owner < position limit n use := by
  simp [order limit n owner use ho hu]

-- full arity is encoded by the distance between the two parentheses
-- for a valid comma-separated list of names.
def gap (n : Nat) := if n = 0 then 1 else 2 * n

theorem arguments (expected actual slots : Nat) :
    gap expected = gap actual ∧ actual ≤ slots ↔
    actual = expected ∧ expected ≤ slots := by
  unfold gap
  split <;> split <;> omega

-- a closed numeric term has the same value for any two choices of names.
-- zero and negative extents can be checked without allocating storage.
inductive term where
  | num (i : Int)
  | name (x : Nat)
  | op (f : Int → Int → Int) (left right : term)

def closed : term → Bool
  | .num _ => true
  | .name _ => false
  | .op _ a b => closed a && closed b

def value (env : Nat → Int) : term → Int
  | .num n => n
  | .name i => env i
  | .op f a b => f (value env a) (value env b)

theorem fixed (e : term) (x y : Nat → Int) (h : closed e) : value x e = value y e := by
  induction e with
  | num => rfl
  | name => simp [closed] at h
  | op f a b ha hb =>
    simp only [closed, Bool.and_eq_true] at h
    simp only [value, ha h.1, hb h.2]

-- a clock may read any register kept unchanged across the struck body.
-- both evaluations see the same value, independently of the predicate.
def mentions (i : Nat) : term → Prop
  | .num _ => False
  | .name j => i = j
  | .op _ a b => mentions i a ∨ mentions i b

theorem clock (e : term) (x y : Nat → Int)
    (same : ∀ i, mentions i e → x i = y i) : value x e = value y e := by
  induction e with
  | num => rfl
  | name i => exact same i rfl
  | op f a b ha hb =>
    have u := ha fun i hi => same i (Or.inl hi)
    have v := hb fun i hi => same i (Or.inr hi)
    simp only [value, u, v]

def verify (p : Nat → Bool) (n : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ 0 (faults p n) 0

theorem observed (p : Nat → Bool) (n : Nat) (s : unified_cavity) (hc : cavity_confined s) :
    let t := verify p n
    ((t.fwd s).signed_phase = s.signed_phase ↔ ∀ i < n, p i = false) ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s := by
  intro t
  refine ⟨?_, t.h_preserves_confinement s hc, t.h_left_inv s⟩
  change s.signed_phase + (faults p n : Int) = s.signed_phase ↔ _
  rw [← exhaustive]
  omega

-- a cursor traverses the coordinates from left to right. the product of
-- the extents still to be visited is the divisor for this coordinate.
def volume (size : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => size start * volume size (start+1) n

def address (size index : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => index start * volume size (start+1) n + address size index (start+1) n

theorem address_lt (size index : Nat → Nat) (start n : Nat)
    (valid : ∀ i, start ≤ i → i < start+n → index i < size i) :
    address size index start n < volume size start n := by
  induction n generalizing start with
  | zero => simp [volume, address]
  | succ n ih =>
    have tail := ih (start+1) fun i hi e => valid i (by omega) (by omega)
    have head := valid start (by omega) (by omega)
    rw [address, volume]
    have h := Nat.mul_le_mul_right (volume size (start+1) n) head
    rw [Nat.succ_mul] at h
    omega

theorem decode_axis (size index : Nat → Nat) (start n : Nat)
    (valid : ∀ i, start ≤ i → i < start+n+1 → index i < size i) :
    let stride := volume size start (n+1) / size start
    let cell := address size index start (n+1)
    stride = volume size (start+1) n ∧ cell / stride = index start ∧
      cell % stride = address size index (start+1) n := by
  have tail := address_lt size index (start+1) n fun i hi e => valid i (by omega) (by omega)
  have head := valid start (by omega) (by omega)
  dsimp
  rw [volume, Nat.mul_div_cancel_left _ (by omega), address]
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt tail,
    Nat.mul_add_mod, Nat.mod_eq_of_lt tail, Nat.add_zero]
  exact ⟨rfl,rfl,rfl⟩

#print axioms address_lt
#print axioms decode_axis
#print axioms order
#print axioms exhaustive
#print axioms agreement
#print axioms anchor
#print axioms room
#print axioms crossing
#print axioms arguments
#print axioms fixed
#print axioms clock
#print axioms observed

-- missing extents have no factor in the reference layout. the checker
-- distinguishes an omitted extent from an explicit zero.
def specified (axes : Nat → Option Nat) (i : Nat) := (axes i).isSome

theorem mixed (axes : Nat → Option Nat) (n : Nat) :
    faults (specified axes) n ≠ 0 ↔ ∃ i < n, ∃ size, axes i = some size := by
  rw [ne_eq, exhaustive]
  constructor
  · intro hn
    apply Classical.byContradiction
    intro h
    apply hn
    intro i hi
    unfold specified
    cases he : axes i with
    | none => rfl
    | some v => exact False.elim (h ⟨i,hi,v,he⟩)
  · rintro ⟨i,hi,v,hv⟩ all
    have h := all i hi
    simp [specified,hv] at h

theorem ends_at_zero (lower : Int) :
    0 < 0 - lower ↔ lower < 0 := by omega

-- a positively sized range can still exceed the selected physical type.
theorem representation (m capacity : Nat) (positive : 0 < m) (nonempty : 0 < capacity) :
    m - 1 ≤ capacity - 1 ↔ m ≤ capacity := by omega

#print axioms mixed
#print axioms ends_at_zero
#print axioms representation
end glean.worlds
