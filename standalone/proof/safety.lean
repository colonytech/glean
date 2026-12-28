import cavity_core
import Init.Data.Nat.Power2.Bitwise

/-!
the safety pass compares mapped register occurrences on half-open intervals.
the token number of a part belongs to its caller. the part's own token
positions follow that number, before the next token of the caller.
-/
namespace glean.safety

open leanonme.cavity_core

def offset (child : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => offset child i + 1 + child i

theorem slots (child : Nat → Nat) {i j : Nat} (lt : i < j) :
    offset child i + 1 + child i ≤ offset child j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rw [offset]
    by_cases eq : i = k
    · subst k
      exact Nat.le_refl _
    · have := ih (by omega)
      omega

theorem inline_range (child : Nat → Nat) (lo hi i k : Nat)
    (hk : k ≤ child i) :
    (offset child lo ≤ offset child i + k ∧ offset child i + k < offset child hi) ↔
    lo ≤ i ∧ i < hi := by
  have mono : ∀ a b, a ≤ b → offset child a ≤ offset child b := by
    intro a b ab
    rcases Nat.eq_or_lt_of_le ab with rfl|lt
    · exact Nat.le_refl _
    · have := slots child lt
      omega
  constructor
  · intro ha
    constructor
    · by_cases hc : i < lo
      · have := slots child hc
        omega
      omega
    · by_cases hc : hi ≤ i
      · have := mono hi i hc
        omega
      omega
  · rintro ⟨a,b⟩
    have := mono lo i a
    have := slots child b
    omega

-- all scans use the same additive failure count. there is no truncation
-- of a failed prefix, including when a guard is never true at runtime.
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count p n + if p n then 1 else 0

theorem counted (p : Nat → Bool) (n : Nat) :
    count p n = 0 ↔ ∀ j < n, p j = false := by
  induction n with
  | zero => simp [count]
  | succ k ih =>
    have hk : (∀ j < k+1, p j = false) ↔ (∀ j < k, p j = false) ∧ p k = false := by
      constructor
      · intro h
        exact ⟨fun j hj => h j (by omega),h k (by omega)⟩
      · rintro ⟨hl,hk⟩ j hj
        by_cases eq : j = k
        · exact eq.symm ▸ hk
        · exact hl j (by omega)
    simp [hk, count, ih]

structure piece where
  size : Nat
  read : Nat → Nat
  write : Nat → Nat

def changed (s : piece) (r : Nat) :=
  count (fun j => r != 0 && s.write j == r) s.size

def clash (s : piece) (r : Nat) := r ≠ 0 ∧ ∃ j < s.size, s.write j = r

theorem unchanged (s : piece) (r : Nat) : changed s r = 0 ↔ ¬clash s r := by
  simp only [changed, counted, clash]
  by_cases eq : r = 0
  · simp [eq]
  · simp [eq]

def disjoint (head body : piece) :=
  count (fun i => changed body (head.read i) != 0) head.size

theorem stable (head body : piece) :
    disjoint head body = 0 ↔ ∀ i < head.size, ¬clash body (head.read i) := by
  simp [disjoint, counted, unchanged]

-- when, each, rungs and let protect every register read in the header.
-- once protects the stamp and its addressing expression, not its predicate.
def strike (clocked : Bool) (stamp : Nat) (index body : piece) :=
  clocked && stamp != 0 && changed body stamp == 0 && disjoint index body == 0 &&
  count (fun i => index.read i == stamp) index.size == 0

theorem strike_ok (clocked : Bool) (stamp : Nat) (index body : piece) :
    strike clocked stamp index body = true ↔
      clocked = true ∧ stamp ≠ 0 ∧ ¬clash body stamp ∧
      (∀ i < index.size, ¬clash body (index.read i)) ∧
      (∀ i < index.size, index.read i ≠ stamp) := by
  simp [strike, unchanged, stable, counted, and_assoc]

-- each direct read is visited, including the reads in subscript expressions.
-- one pair of unequal literal coordinates suffices for disjoint addresses.
abbrev digits := Nat → Option Int

def differs (a b : digits) (i : Nat) :=
  match a i, b i with
  | some x, some y => x != y
  | _, _ => false

def realizes (a : digits) (value : Nat → Int) (n : Nat) :=
  ∀ i < n, ∀ x, a i = some x → value i = x

theorem literal_clear (a b : digits) (n : Nat) (x y : Nat → Int)
    (ax : realizes a x n) (byv : realizes b y n)
    (sep : count (differs a b) n ≠ 0) :
    ∃ i < n, x i ≠ y i := by
  apply Classical.byContradiction
  intro bad
  apply sep
  rw [counted]
  intro i hi
  unfold differs
  split
  · next m k hm hk =>
      have eq : x i = y i := by
        apply Classical.byContradiction
        intro h
        exact bad ⟨i,hi,h⟩
      have := ax i hi m hm
      have := byv i hi k hk
      simp [show m = k by omega]
  · rfl

def exchange (trade : Bool) (a b : Nat) (same_ring : Bool) (e : piece) :=
  (if trade then a != b else same_ring) &&
    count (fun i => e.read i == a || e.read i == b) e.size == 0

theorem exchange_ok (trade : Bool) (a b : Nat) (same_ring : Bool) (e : piece) :
    exchange trade a b same_ring e = true ↔
    (if trade then a ≠ b else same_ring = true) ∧
      (∀ i < e.size, e.read i ≠ a ∧ e.read i ≠ b) := by
  cases trade <;> simp [exchange, counted]

theorem xor_width (m : Nat) (hm : m ≠ 0) :
    (m &&& (m-1)) = 0 ↔ m.isPowerOfTwo :=
  Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hm

-- a nested loan changes the extent only at the same mapped wire.
def bound (old new wire at_reg : Nat) :=
  if at_reg = wire then old + new - old else old

theorem innermost (old new wire at_reg : Nat) :
    bound old new wire at_reg = (if at_reg = wire then new else old) := by
  unfold bound
  split <;> omega

def answer (wire : Nat) (lent : Nat → Bool) (kept body : piece) :=
  changed body wire == 0 && disjoint kept body == 0 &&
    count (fun i => body.write i != 0 && !lent (body.write i)) body.size != 0

theorem separation (wire : Nat) (lent : Nat → Bool) (kept body : piece) :
    answer wire lent kept body = true ↔ ¬clash body wire ∧
      (∀ i < kept.size, ¬clash body (kept.read i)) ∧
      (∃ i < body.size, body.write i ≠ 0 ∧ lent (body.write i) = false) := by
  simp only [answer, Bool.and_eq_true, beq_iff_eq, unchanged, stable, and_assoc,
    bne_iff_ne]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro ne
    apply Classical.byContradiction
    intro bad
    apply ne
    rw [counted]
    intro i hi
    by_cases hw : body.write i = 0
    · simp [hw]
    · have hn : lent (body.write i) ≠ false := fun hl => bad ⟨i,hi,hw,hl⟩
      cases h : lent (body.write i) <;> simp [h] at *
  · rintro ⟨i,hi,hw,hl⟩ eq
    have hb := (counted _ _).mp eq i hi
    simp [hw,hl] at hb

-- the change in signed phase observes the full refusal count. undo keeps
-- the shared generation and restores the exact input with no exterior log.
def check (p : Nat → Bool) (n : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ 0 (count p n) 0

theorem observable (p : Nat → Bool) (n : Nat) (s : unified_cavity) (hc : cavity_confined s) :
    let t := check p n
    ((t.fwd s).signed_phase = s.signed_phase ↔ ∀ i < n, p i = false) ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s := by
  intro t
  refine ⟨?_, t.h_preserves_confinement s hc, t.h_left_inv s⟩
  change s.signed_phase + (count p n : Int) = s.signed_phase ↔ _
  rw [← counted]
  omega

-- one slot carries one occurrence. a write turns a positive id into
-- its negative. zero is reserved for positions without a register.
def tagged (r : Nat) (write : Bool) : Int :=
  (r : Int) - if write then 2 * (r : Int) else 0

theorem destination (r x : Nat) (write : Bool) (hx : x ≠ 0) :
    tagged r write = -(x : Int) ↔ r = x ∧ write = true := by
  cases write <;> simp [tagged] <;> omega

theorem mentions (r x : Nat) (write : Bool) :
    (tagged r write = x ∨ tagged r write = -(x : Int)) ↔ r = x := by
  cases write <;> simp [tagged] <;> omega

-- the second half of a question undoes its braid. that half refers
-- to the same places in reverse order, so a single scan suffices.
def backwards (s : piece) : piece :=
  ⟨s.size, fun i => s.read (s.size - 1 - i), fun i => s.write (s.size - 1 - i)⟩

theorem back_clash (s : piece) (x : Nat) :
    clash (backwards s) x ↔ clash s x := by
  unfold clash backwards
  dsimp
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨s.size - 1 - i,by omega,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨s.size - 1 - i,by omega,by rwa [show s.size - 1 - (s.size - 1 - i) = i by omega]⟩

theorem back_separate (kept body : piece) :
    disjoint (backwards kept) (backwards body) = 0 ↔ disjoint kept body = 0 := by
  simp only [stable, back_clash]
  change (∀ i < kept.size, ¬clash body (kept.read (kept.size - 1 - i))) ↔ _
  constructor
  · intro h i hi
    have f := h (kept.size - 1 - i) (by omega)
    rwa [show kept.size - 1 - (kept.size - 1 - i) = i by omega] at f
  · intro h i hi
    exact h _ (by omega)

#print axioms slots
#print axioms inline_range
#print axioms counted
#print axioms unchanged
#print axioms stable
#print axioms strike_ok
#print axioms literal_clear
#print axioms exchange_ok
#print axioms xor_width
#print axioms innermost
#print axioms separation
#print axioms observable
#print axioms destination
#print axioms mentions
#print axioms back_clash
#print axioms back_separate

-- the default ring of an unknown name has one element. an otherwise
-- unresolved register still has an identity for dependency checks. the
-- first matching token is unique, independently of renaming at call sites.
def first (word : Nat → Nat) (v i : Nat) :=
  word i = v ∧ ∀ j < i, word j ≠ v

theorem symbolic (word : Nat → Nat) (x y i j fields : Nat)
    (hi : first word x i) (hj : first word y j) :
    fields + i + 1 = fields + j + 1 ↔ x = y := by
  obtain ⟨hxi,pi⟩ := hi
  obtain ⟨hyj,pj⟩ := hj
  constructor
  · intro h
    have : i = j := by omega
    subst j
    exact hxi.symm.trans hyj
  · intro eq
    have le : i ≤ j := Nat.le_of_not_gt fun bad => pi j bad (hyj.trans eq.symm)
    have ge : j ≤ i := Nat.le_of_not_gt fun bad => pj i bad (hxi.trans eq)
    omega

theorem separate_ids (fields slot i : Nat) (visible : slot ≤ fields) :
    slot ≠ fields + i + 1 := by omega

-- zero means there is no loan. every extent, including zero, is tagged
-- by its successor. entering and leaving a nested loan preserve this code.
def code (n : Option Nat) : Int :=
  match n with
  | none => 0
  | some m => m + 1

theorem loan_scope (before within : Option Nat) :
    let d := code within - code before
    code before + d = code within ∧ code within - d = code before := by
  intro d
  dsimp [d]
  omega

theorem loan_limit (n : Nat) (k : Int) :
    code (some n) ≠ 0 ∧ ((k < 0 ∨ k ≥ code (some n) - 1) ↔ ¬ (0 ≤ k ∧ k < n)) := by
  simp only [code]
  omega

#print axioms symbolic
#print axioms separate_ids
#print axioms loan_scope
#print axioms loan_limit

-- compare source numerals before the target reduces arithmetic to a word.
-- a single carry and a 32-bit limb change places through an exact division.
def limb := 4294967296

theorem push_digit (x d b : Nat) (hx : x < limb) (hd : d < b)
    (hb : b ≤ 16) :
    let y := x * b + d
    y < 2^63 ∧ y / limb < b ∧ y % limb < limb ∧
    (y / limb * limb + y % limb) / b = x ∧
    (y / limb * limb + y % limb) % b = d := by
  intro y
  have h : y < limb * b := calc
    _ < x * b + b := Nat.add_lt_add_left hd _
    _ = (x+1) * b := (Nat.succ_mul x b).symm
    _ ≤ _ := Nat.mul_le_mul_right b hx
  have nz : 0 < b := by omega
  have rt := Nat.div_add_mod y limb
  rw [Nat.mul_comm limb] at rt
  rw [rt]
  refine ⟨?_,?_,Nat.mod_lt _ (by decide),?_,?_⟩
  · unfold limb at h
    omega
  · exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm]; exact h)
  · dsimp [y]
    rw [Nat.add_comm, Nat.mul_comm x, Nat.add_mul_div_left _ _ nz, Nat.div_eq_of_lt hd]
    simp
  · dsimp [y]
    rw [Nat.add_comm, Nat.mul_comm x, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

-- after consuming a low limb the remaining high part needs only its carry.
theorem propagate (high x b d : Nat) :
    (high * limb + x) * b + d =
      (high * b + (x * b + d) / limb) * limb + (x * b + d) % limb := by
  rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc, Nat.add_assoc,
    Nat.mul_comm ((x*b+d)/limb), Nat.div_add_mod, Nat.mul_right_comm high]

theorem fits_digits (n : Nat) : 16^n ≤ limb^((n+7)/8) := by
  have h : limb = 16^8 := by decide
  rw [h, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem no_final_carry (v n : Nat) (h : v < 16^n) :
    v / limb^((n+7)/8) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (fits_digits n))

-- the first unequal high limb decides order. further differences can
-- increase the mismatch count but cannot change that decision.
theorem compare_step (x y a b misses smaller : Nat) (ha : a < limb) (hb : b < limb)
    (eq : misses = 0 ↔ x = y) (lt : smaller = 1 ↔ x < y) (one : smaller ≤ 1) :
    let m := misses + if a = b then 0 else 1
    let s := smaller + if misses = 0 ∧ a < b then 1 else 0
    (m = 0 ↔ x*limb+a = y*limb+b) ∧ (s = 1 ↔ x*limb+a < y*limb+b) ∧
    s ≤ 1 ∧ m - (if a = b then 0 else 1) = misses ∧
    s - (if misses = 0 ∧ a < b then 1 else 0) = smaller := by
  unfold limb at *
  dsimp only
  split <;> split <;> omega

theorem no_word_alias (n : Nat) :
    n + 2^64 ≠ n ∧ (n + 2^64) % 2^64 = n % 2^64 := by omega

#print axioms push_digit
#print axioms propagate
#print axioms fits_digits
#print axioms no_final_carry
#print axioms compare_step
#print axioms no_word_alias

end glean.safety
