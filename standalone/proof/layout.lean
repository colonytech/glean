import cavity_core

/-!
a caller carries the active world along its path. renaming is simultaneous
within one call and composes from the innermost call outwards. row offsets
include the delimiters. the arena stride is in bytes.
-/
namespace glean.layout
open leanonme.cavity_core

structure frames where
  parent : Nat → Nat
  world : Nat → Nat
  width : Nat → Nat
  rename : Nat → Nat → Nat
  earlier : ∀ i, 0 < i → parent i < i
  inherits : ∀ i, 0 < parent i → world i = world (parent i)
  base : parent 0 = 0
  neutral : ∀ name, rename 0 name = name

def row (f : frames) : Nat → Nat
  | 0 => 0
  | j+1 => row f j + f.width j

theorem row_le (f : frames) {i j : Nat} (h : i ≤ j) : row f i ≤ row f j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · simp [e]
    · have := ih (by omega)
      rw [row]
      omega

theorem disjoint (f : frames) {i j k : Nat} (h : i < j) (hk : k < f.width i) :
    row f i + k < row f j := by
  have a := row_le f (i := i+1) (j := j) h
  rw [row] at a
  omega

def ancestor (f : frames) : Nat → Nat → Nat
  | i, 0 => i
  | i, n+1 => ancestor f (f.parent i) n

theorem end_of_chain (f : frames) (i n : Nat) (h : i ≤ n) :
    ancestor f i n = 0 := by
  induction n generalizing i with
  | zero => simp [ancestor, show i = 0 by omega]
  | succ n ih =>
    rw [ancestor]
    apply ih
    by_cases hi : i = 0
    · simp [hi, f.base]
    · have := f.earlier i (by omega)
      omega

def resolve (f : frames) : Nat → Nat → Nat → Nat
  | _, 0, r => r
  | i, n+1, r => resolve f (f.parent i) n (f.rename i r)

theorem empty (f : frames) (r n : Nat) : resolve f 0 n r = r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [resolve, f.base, f.neutral, ih]

theorem enough (f : frames) (i n m r : Nat) (h : i ≤ n) :
    resolve f i (n+m) r = resolve f i n r := by
  induction n generalizing i r with
  | zero => simp [show i = 0 by omega, empty]
  | succ n ih =>
    rw [Nat.succ_add, resolve, resolve]
    apply ih
    by_cases hi : i = 0
    · simp [hi, f.base]
    · have := f.earlier i (by omega)
      omega

theorem same_world (f : frames) (i n : Nat) (h : 0 < ancestor f i n) :
    f.world (ancestor f i n) = f.world i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [ancestor] at h ⊢
    have h' : 0 < f.parent i := by
      by_cases e : 0 < f.parent i
      · exact e
      have := end_of_chain f (f.parent i) n (by omega)
      omega
    exact (ih _ h).trans (f.inherits i h').symm

-- the first matching pair wins. a later pair never renames the value
-- supplied by an earlier pair in this same frame.
def bindings (key value : Nat → Nat) (r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => if key n = r then value n else bindings key value r n

theorem choice (key value : Nat → Nat) {i n r : Nat} (h : i < n)
    (hit : key i = r) (last : ∀ j, i < j → j < n → key j ≠ r) :
    bindings key value r n = value i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bindings]
    by_cases e : n = i
    · simp [e, hit]
    · rw [ite_eq_right (last n (by omega) (by omega))]
      exact ih (by omega) (fun j a b => last j a (by omega))

def address (stride lane index width : Nat) := stride * lane + index * width

theorem no_alias {stride a b i j u v : Nat} (h : a < b)
    (hi : (i+1)*u ≤ stride) (hu : 0 < u) :
    address stride a i u < address stride b j v := by
  have hn := Nat.mul_le_mul_left stride h
  rw [Nat.mul_succ] at hn
  rw [Nat.succ_mul] at hi
  unfold address
  omega

def double_to_fit (used stride : Nat) := max (stride * 2) (used * 128)

theorem covers (used stride : Nat) :
    used * 128 ≤ double_to_fit used stride ∧
    stride * 2 ≤ double_to_fit used stride := by
  unfold double_to_fit
  omega

theorem rows_fit (base n stride : Nat) :
    (base ≤ stride / 4 ∧ n ≤ (stride / 4 - base) / 10) ↔
    (base + n * 10) * 4 ≤ stride := by omega

theorem native_fit (bytes tokens statements blocks lets : Nat)
    (ht : tokens ≤ bytes) (hs : statements + blocks ≤ tokens)
    (hl : lets ≤ statements) :
    (14*tokens + 10*statements + 9*blocks + 3*lets) * 4 ≤ bytes * 128 := by omega

def observed (expected actual : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ 0
    (if expected = actual then 0 else 1) 0

theorem checked (s : unified_cavity) (h : cavity_confined s) (expected actual : Nat) :
    let t := observed expected actual
    ((t.fwd s).signed_phase = s.signed_phase ↔ expected = actual) ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s := by
  intro t
  refine ⟨?_, t.h_preserves_confinement s h, t.h_left_inv s⟩
  change s.signed_phase + (if expected = actual then 0 else 1 : Int) = s.signed_phase ↔ _
  split <;> omega

theorem wrong_mapping (s : unified_cavity) (h : cavity_confined s)
    (f : frames) (i n r : Nat) (d : resolve f i n r ≠ r) :
    ((observed (resolve f i n r) r).fwd s).signed_phase ≠ s.signed_phase :=
  fun e => d ((checked s h _ _).1.mp e)

-- a shared part can be expanded more often than its source length.
-- retries start from the same input and precede all observable effects.
def capacity (initial : Nat) : Nat → Nat
  | 0 => initial
  | n+1 => 2 * capacity initial n

theorem growth (initial n : Nat) (h : initial > 0) :
    n < capacity initial n := by
  induction n with
  | zero => exact h
  | succ n ih => rw [capacity]; omega

theorem eventual (initial frames rows : Nat) (h : initial > 0) :
    ∃ k, frames < capacity initial k ∧ rows < capacity initial k := by
  have := growth initial (frames + rows) h
  exact ⟨frames + rows, by omega, by omega⟩

def replay (s : unified_cavity) (n : Nat) :=
  (observed n n).rev ((observed n n).fwd s)

theorem clean_retry (s : unified_cavity) (h : cavity_confined s) (n : Nat) :
    replay s n = s ∧ cavity_confined (replay s n) := by
  have r : replay s n = s := (checked s h n n).2.2
  exact ⟨r, r.symm ▸ h⟩

#print axioms growth
#print axioms eventual
#print axioms clean_retry
#print axioms row_le
#print axioms disjoint
#print axioms end_of_chain
#print axioms empty
#print axioms enough
#print axioms same_world
#print axioms choice
#print axioms no_alias
#print axioms covers
#print axioms rows_fit
#print axioms native_fit
#print axioms checked
#print axioms wrong_mapping
end glean.layout
