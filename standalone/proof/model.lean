import cavity_core

/-!
word addresses in source/core/18-blocks.glean and the tag recognizer in
source/core/13z-ircheck.glean. indices and counts are mathematical naturals.
the representation lemmas name the additional machine width conditions.
-/
namespace glean.native

open leanonme.cavity_core

structure statement where
  token : Nat
  helper : Nat
  binding : Bool

-- the first n entries are the resolved statements of one block.
abbrev block := Nat → statement

variable (src : block) (b n : Nat)

def q (j : Nat) : Nat := if (src j).binding then 1 else 0

def rank : Nat → Nat
  | 0 => 0
  | j + 1 => rank j + q src j

theorem rank_bounds {i j : Nat} (h : i ≤ j) :
    rank src i ≤ rank src j ∧ rank src j - rank src i ≤ j - i := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            simp
  | succ j ih =>
    by_cases hi : i = j + 1
    · subst i
      simp
    · have := ih (by omega)
      rw [rank]
      unfold q
      split <;> omega

def enter_rev := b + 6 + n * 5
def after_lets := enter_rev b n + rank src n * 5
def finish := after_lets src b n + n * 5 - rank src n * 2
def next_block := b + (9 + n * 10 + rank src n * 3)

def forward (j : Nat) := b + 5 + j * 5
def restore (j : Nat) := enter_rev b n + rank src j * 5

-- reverse visits positions n - 1 down to 0. a pop occupies three words.
def cursor (j : Nat) :=
  after_lets src b n + (n - j) * 5 - (rank src n - rank src j) * 2

def u (j : Nat) :=
  after_lets src b n + (n - j - 1) * 5 - (rank src n - rank src j - q src j) * 2

def v (j : Nat) :=
  u src b n j * (1 - q src j) + restore src b n j * q src j

theorem block_boundaries :
    forward b 0 = b + 5 ∧
    forward b n + 1 = enter_rev b n ∧
    restore src b n 0 = enter_rev b n ∧
    restore src b n n = after_lets src b n ∧
    cursor src b n n = after_lets src b n ∧
    cursor src b n 0 = finish src b n ∧
    finish src b n + 3 = next_block src b n := by
  simp [forward, enter_rev, restore, after_lets, cursor, finish, next_block, rank]
  omega

-- each interval begins where its predecessor ends. zero-width restore
-- intervals are skipped. along with block_boundaries this covers all lengths.
theorem adjacent {j : Nat} (h : j < n) :
    forward b (j+1) = forward b j + 5 ∧
    restore src b n (j+1) = restore src b n j + 5 * q src j ∧
    u src b n j = cursor src b n (j+1) ∧
    u src b n j + (5 - 2 * q src j) = cursor src b n j := by
  have hh := (rank_bounds src h).1
  rw [rank] at hh
  unfold forward restore u cursor after_lets
  rw [rank]
  unfold q at *
  cases he : (src j).binding <;> simp [he] at * <;> omega

theorem destinations (j : Nat) :
    (src j).binding = true → v src b n j = restore src b n j := by
  intro h
  simp [v, q, h]

theorem nonbinding (j : Nat) :
    (src j).binding = false → v src b n j = u src b n j := by
  intro h
  simp [v, q, h]

-- all calls point to disjoint five-word slots, including the restore pass.
theorem slots {j : Nat} (hj : j < n) :
    b + 5 ≤ forward b j ∧ forward b j + 5 < enter_rev b n ∧
    enter_rev b n ≤ v src b n j ∧ v src b n j + 5 ≤ finish src b n ∧
    after_lets src b n ≤ u src b n j ∧ u src b n j + 3 ≤ finish src b n ∧
    ((src j).binding → v src b n j + 5 ≤ after_lets src b n) := by
  have hb := rank_bounds src hj
  have hz := rank_bounds src (Nat.zero_le j)
  rw [rank] at hz
  rw [rank] at hb
  cases he : (src j).binding <;>
    simp [v, u, restore, q, he, after_lets, finish, enter_rev, forward] at * <;>
    omega

theorem nonoverlap {i j : Nat} (hi : i < j) (hj : j < n) :
    forward b i + 5 ≤ forward b j ∧
    (v src b n i + 5 ≤ v src b n j ∨ v src b n j + 5 ≤ v src b n i) ∧
    u src b n j + (5 - 2 * q src j) ≤ u src b n i := by
  have h₁ := rank_bounds src hi
  have h₂ := rank_bounds src hj
  rw [rank] at h₁
  rw [rank] at h₂
  cases ei : (src i).binding <;> cases ej : (src j).binding <;>
    simp [v, u, restore, q, ei, ej, after_lets, forward] at * <;>
    omega

-- the prelude restores all lets. at the reverse visit of j, the pops
-- from the suffix expose the same lexical depth as the forward visit.
def depth (initial j : Nat) :=
  initial + rank src n - (rank src n - rank src j)

theorem scope (initial : Nat) {j : Nat} (hj : j < n) :
    depth src n initial (j+1) = initial + rank src j + q src j ∧
    depth src n initial (j+1) - q src j = depth src n initial j ∧
    depth src n initial j = initial + rank src j ∧
    depth src n initial 0 = initial := by
  have h := (rank_bounds src hj).1
  unfold depth
  simp only [rank] at *
  omega

theorem crosses (f : Nat → Nat) (p : Nat) :
    (f 0 ≤ p ∧ p < f n → ∃ j < n, f j ≤ p ∧ p < f (j+1)) ∧
    (f n ≤ p ∧ p < f 0 → ∃ j < n, f (j+1) ≤ p ∧ p < f j) := by
  induction n with
  | zero => constructor <;> intro h <;> omega
  | succ k ih =>
    constructor
    · intro h
      by_cases hh : p < f k
      · obtain ⟨j, hj, hw⟩ := ih.1 ⟨h.1, hh⟩
        exact ⟨j, by omega, hw⟩
      · exact ⟨k, by omega, by omega⟩
    · intro h
      by_cases hh : f k ≤ p
      · obtain ⟨j, hj, hw⟩ := ih.2 ⟨hh, h.2⟩
        exact ⟨j, by omega, hw⟩
      · exact ⟨k, by omega, by omega⟩

-- every word is occupied, including the two branches of an empty block.
theorem coverage (p : Nat) (lo : b ≤ p) (hi : p < next_block src b n) :
    (b ≤ p ∧ p < b + 5) ∨ p + 1 = enter_rev b n ∨
    (finish src b n ≤ p ∧ p < finish src b n + 3) ∨
    ∃ j < n,
      (forward b j ≤ p ∧ p < forward b j + 5) ∨
      (v src b n j ≤ p ∧ p < v src b n j + 5) ∨
      ((src j).binding ∧ u src b n j ≤ p ∧ p < u src b n j + 3) := by
  have bounds := block_boundaries src b n
  by_cases hp : p < b + 5
  · exact .inl ⟨lo, hp⟩
  right
  by_cases hb : p + 1 = enter_rev b n
  · exact .inl hb
  right
  by_cases hr : finish src b n ≤ p
  · exact .inl ⟨hr, by omega⟩
  right
  by_cases hf : p < enter_rev b n
  · obtain ⟨j,hj,hw⟩ := (crosses n (forward b) p).1 (by omega)
    exact ⟨j, hj, .inl (by rw [← (adjacent src b n hj).1]; exact hw)⟩
  by_cases hv : p < after_lets src b n
  · obtain ⟨j,hj,hw⟩ := (crosses n (restore src b n) p).1 (by omega)
    rw [(adjacent src b n hj).2.1] at hw
    have hx : (src j).binding = true := by
      by_cases h : (src j).binding = true
      · exact h
      simp [q, h] at hw
      omega
    refine ⟨j, hj, .inr (.inl ?_)⟩
    rw [destinations src b n j hx]
    simpa [q, hx] using hw
  · obtain ⟨j,hj,hw⟩ := (crosses n (cursor src b n) p).2 (by omega)
    have hc := (adjacent src b n hj).2.2
    rw [← hc.1, ← hc.2] at hw
    refine ⟨j,hj,.inr ?_⟩
    cases he : (src j).binding
    · left
      rw [nonbinding src b n j he]
      simpa [q, he] using hw
    · exact .inr ⟨rfl, by simpa [q, he] using hw⟩

-- the five arm64 words at s and v. the low 26 bits of a signed
-- displacement are its euclidean residue modulo 2^26.
structure call where
  low : Nat
  high : Nat
  direction : Nat
  enabled : Nat
  link : Nat

def emit (t target at_word : Nat) (rev : Bool) : call :=
  ⟨3531603968 ||| ((t &&& 65535) <<< 5),
   4070572032 ||| ((t >>> 16) <<< 5),
   if rev then 3531604001 else 3531603969,
   3531604002,
   2483027968 ||| (((target : Int) - (at_word + 4 : Nat)) % 67108864).toNat⟩

def decodes (w : call) (t target at_word : Nat) (rev : Bool) : Prop :=
  let bits : Int := w.link % 67108864
  w.low / 2097152 = 1684 ∧ w.low % 32 = 0 ∧
  w.high / 2097152 = 1941 ∧ w.high % 32 = 0 ∧
  w.low / 32 % 65536 + w.high / 32 % 65536 * 65536 = t ∧
  w.direction = (if rev then 3531604001 else 3531603969) ∧
  w.enabled = 3531604002 ∧ w.link / 67108864 = 37 ∧
  (at_word : Int) + 4 + (if bits < 33554432 then bits else bits - 67108864) = target

theorem recovered (t target pc : Nat) (rev : Bool) (ht : t < 4294967296)
    (hl : pc + 4 ≤ target + 33554432) (hr : target < pc + 4 + 33554432) :
    decodes (emit t target pc rev) t target pc rev := by
  have low : 3531603968 ||| ((t &&& 65535) <<< 5) = 3531603968 + t % 65536 * 32 := by
    rw [show 65535 = 2^16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 21) (b := t % 65536 * 32) (by omega) 1684).symm
  have high : 4070572032 ||| ((t >>> 16) <<< 5) = 4070572032 + t / 65536 * 32 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 21) (b := t / 65536 * 32) (by omega) 1941).symm
  let d := (((target : Int) - (pc + 4 : Nat)) % 67108864).toNat
  have link : 2483027968 ||| d = 2483027968 + d :=
    (Nat.two_pow_add_eq_or_of_lt (i := 26) (b := d) (by unfold d; omega) 37).symm
  unfold d at link
  simp only [decodes, emit, low, high, link]
  simp
  split <;> omega

-- all calls of a block in the machine address range recover the same
-- token and helper in each direction. the two pcs are distinct.
theorem paired {j : Nat} (hj : j < n) (ht : (src j).token < 4294967296)
    (hs : next_block src b n ≤ 33554432) (hp : (src j).helper < 33554432) :
    let t := (src j).token
    let p := (src j).helper
    let s := forward b j
    let r := v src b n j
    s ≠ r ∧ decodes (emit t p s false) t p s false ∧
    decodes (emit t p r true) t p r true := by
  have h := slots src b n hj
  have he := block_boundaries src b n
  dsimp only
  refine ⟨by omega, recovered _ _ _ _ ht ?_ ?_, recovered _ _ _ _ ht ?_ ?_⟩ <;> omega

-- helper resolution is parameterized by the token and branch destination.
-- the caller supplies a lawful reversible effect for each operation, under
-- its reconstructed let scope. let bindings change only that scope.
def neutral : cavity_transition where
  fwd := id
  rev := id
  h_left_inv _ := rfl
  h_right_inv _ := rfl
  h_preserves_confinement _ h := h

def then_do (x y : cavity_transition) : cavity_transition where
  fwd s := y.fwd (x.fwd s)
  rev s := x.rev (y.rev s)
  h_left_inv s := by rw [y.h_left_inv, x.h_left_inv]
  h_right_inv s := by rw [x.h_right_inv, y.h_right_inv]
  h_preserves_confinement s h :=
    y.h_preserves_confinement _ (x.h_preserves_confinement s h)

variable (resolve : Nat → Nat → Nat → cavity_transition)

def effect (j : Nat) :=
  if (src j).binding then neutral
  else resolve (src j).token (src j).helper (rank src j)

def execute (op : Nat → cavity_transition) : Nat → cavity_transition
  | 0 => neutral
  | i+1 => then_do (execute op i) (op i)

theorem rewind (s : unified_cavity) (h : cavity_confined s) :
    let t := execute (effect src resolve) n
    cavity_confined (t.fwd s) ∧ (t.fwd s).exterior_history_bytes = 0 ∧
    t.rev (t.fwd s) = s ∧ t.fwd (t.rev s) = s := by
  intro t
  have hc := t.h_preserves_confinement s h
  exact ⟨hc, hc.2.2, t.h_left_inv s, t.h_right_inv s⟩

def drop_at (op : Nat → cavity_transition) (j k : Nat) :=
  if k = j then neutral else op k

theorem before_omission (op : Nat → cavity_transition) {j : Nat} (h : n ≤ j) :
    execute (drop_at op j) n = execute op n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [execute, ih (by omega), show drop_at op j k = op k by simp [drop_at, show k ≠ j by omega]]

-- removal of a single state-changing call is observable even after any
-- number of further lawful calls, independent of the initial generation.
theorem skipped_call (op : Nat → cavity_transition) (s : unified_cavity)
    {j : Nat} (h : j < n)
    (active : (op j).fwd ((execute op j).fwd s) ≠ (execute op j).fwd s) :
    (execute op n).fwd s ≠ (execute (drop_at op j) n).fwd s := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases he : j = k
    · subst k
      rw [execute, execute, before_omission j op (Nat.le_refl j)]
      simpa [drop_at, then_do, neutral] using active
    · intro eq
      apply ih (by omega)
      have hstep := congrArg (op k).rev eq
      simp only [execute, then_do, show drop_at op j k = op k by simp [drop_at, Ne.symm he],
        cavity_transition.h_left_inv] at hstep
      exact hstep

theorem one_sided_omission (op : Nat → cavity_transition) (s : unified_cavity)
    {j : Nat} (h : j < n)
    (active : (op j).fwd ((execute op j).fwd s) ≠ (execute op j).fwd s) :
    let full := execute op n
    let cut := execute (drop_at op j) n
    cut.rev (full.fwd s) ≠ s ∧ full.rev (cut.fwd s) ≠ s := by
  intro full cut
  have diff : full.fwd s ≠ cut.fwd s := skipped_call n op s h active
  constructor
  · intro eq
    exact diff ((cut.h_right_inv _).symm.trans (congrArg cut.fwd eq))
  · intro eq
    exact diff ((full.h_right_inv _).symm.trans (congrArg full.fwd eq)).symm

#print axioms rank_bounds
#print axioms block_boundaries
#print axioms adjacent
#print axioms destinations
#print axioms nonbinding
#print axioms slots
#print axioms nonoverlap
#print axioms scope
#print axioms crosses
#print axioms coverage
#print axioms recovered
#print axioms paired
#print axioms rewind
#print axioms before_omission
#print axioms skipped_call
#print axioms one_sided_omission

end glean.native

namespace glean.records

open leanonme.cavity_core leanonme.jolt_spec

-- the dfa of checks/records.glean. fin 41 enforces a fixed number of
-- states even though neither the input length nor the row count is fixed.
abbrev stream := Nat → Fin 256

def allowed (q byte : Nat) : Prop :=
  (q = 1 ∧ byte < 4) ∨ (2 ≤ q ∧ q ≤ 8 ∧ byte = 0) ∨ 9 ≤ q

instance (q byte : Nat) : Decidable (allowed q byte) := by
  unfold allowed
  infer_instance

def step (state : Fin 41) (byte : Fin 256) : Fin 41 :=
  if 0 < state.val ∧ allowed state.val byte.val then
    if h : state.val = 40 then 1 else ⟨state.val + 1, by omega⟩
  else 0

variable (data : stream)

def run : Nat → Fin 41
  | 0 => 1
  | k+1 => step (run k) (data k)

def valid (n : Nat) := ∀ i < n, allowed (i % 40 + 1) (data i).val

theorem run_state (n : Nat) :
    ((run data n).val = n % 40 + 1 ∧ valid data n) ∨
    ((run data n).val = 0 ∧ ¬ valid data n) := by
  induction n with
  | zero =>
    left
    exact ⟨rfl, by intro i h; omega⟩
  | succ k ih =>
    have more : valid data (k+1) ↔ valid data k ∧ allowed (k % 40 + 1) (data k).val := by
      constructor
      · intro h
        exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
      · rintro ⟨h, hk⟩ i hi
        by_cases he : i = k
        · exact he ▸ hk
        · exact h i (by omega)
    rw [run]
    rcases ih with ⟨hp, hv⟩ | ⟨hp, hv⟩
    · by_cases ha : allowed (k % 40 + 1) (data k).val
      · left
        refine ⟨?_, more.mpr ⟨hv,ha⟩⟩
        simp only [step, hp, Nat.zero_lt_succ, ha, and_self, ite_true]
        split
        · change 1 = _
          omega
        · simp
          omega
      · right
        exact ⟨by simp [step, hp, ha], fun h => ha (more.mp h).2⟩
    · right
      exact ⟨by simp [step, hp], fun h => hv (more.mp h).1⟩

theorem accepts (n : Nat) :
    (run data n).val = 1 ↔ n % 40 = 0 ∧ valid data n := by
  rcases run_state data n with ⟨hp,hv⟩ | ⟨hp,hv⟩ <;> simp [hp,hv]

-- masked low word and full high word of the little-endian tag.
theorem mask (lo hi : Nat) (h : lo < 2^32) :
    ((lo &&& 4294967292) ||| hi) = 0 ↔ lo < 4 ∧ hi = 0 := by
  rw [Nat.or_eq_zero_iff]
  have hdiv : (lo &&& 4294967292) / 2^2 = lo / 2^2 := by
    rw [Nat.and_div_two_pow]
    change (lo / 4 &&& (2^30 - 1)) = lo / 4
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  have hmod : (lo &&& 4294967292) % 2^2 = 0 := by
    rw [Nat.and_mod_two_pow]
    change (lo % 4 &&& 0) = 0
    simp
  omega

def word (p : Nat) :=
  (data p).val + 256 * (data (p+1)).val +
  65536 * (data (p+2)).val + 16777216 * (data (p+3)).val

theorem word_bound (p : Nat) : word data p < 2^32 := by
  unfold word
  omega

def tag (p : Nat) :=
  ((word data p &&& 4294967292) ||| word data (p+4)) = 0

instance (p : Nat) : Decidable (tag data p) := by
  unfold tag
  infer_instance

theorem tag_columns (p : Nat) :
    tag data p ↔ ∀ k < 40, allowed (k+1) (data (p+k)).val := by
  rw [tag, mask _ _ (word_bound data p)]
  simp only [word, Nat.add_assoc, Nat.reduceAdd]
  constructor
  · intro h k hk
    by_cases hl : k < 8
    · have cases8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [allowed, Nat.add_zero] <;> omega
    · exact .inr (.inr (by omega))
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    have h7 := h 7 (by decide)
    simp only [allowed, Nat.add_zero] at *
    omega

theorem rows (n : Nat) :
    (run data (n*40)).val = 1 ↔ ∀ i < n, tag data (i*40) := by
  rw [accepts]
  constructor
  · intro h i hi
    rw [tag_columns]
    intro k hk
    have eq : (i*40+k) % 40 = k := by omega
    simpa only [eq] using h.2 (i*40+k) (by omega)
  · intro h
    refine ⟨by omega, ?_⟩
    intro j hj
    have col := (tag_columns data _).mp (h (j/40) (by omega)) (j%40) (by omega)
    rwa [show j / 40 * 40 + j % 40 = j by omega] at col

def errors : Nat → Nat
  | 0 => 0
  | n+1 => errors n + if tag data (n*40) then 0 else 1

theorem no_errors (n : Nat) :
    errors data n = 0 ↔ ∀ i < n, tag data (i*40) := by
  induction n with
  | zero => simp [errors]
  | succ k ih =>
    rw [errors, Nat.add_eq_zero_iff, ih]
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

theorem fits (base count capacity : Int) :
    (0 ≤ base ∧ base ≤ capacity ∧ 0 ≤ count ∧ count ≤ (capacity - base) / 10) ↔
    (0 ≤ base ∧ 0 ≤ count ∧ base + count * 10 ≤ capacity) := by omega

-- accumulate failures in signed_phase. comparing to the entry phase
-- observes exactly the language test and rewinding needs no saved stream.
def inspect (n : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ 0 (errors data n) 0

theorem certified (n : Nat) (s : unified_cavity) (h : cavity_confined s) :
    let t := inspect data n
    ((t.fwd s).signed_phase = s.signed_phase ↔ (run data (n*40)).val = 1) ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s := by
  intro t
  refine ⟨?_, t.h_preserves_confinement s h, t.h_left_inv s⟩
  change s.signed_phase + (errors data n : Int) = s.signed_phase ↔ _
  rw [rows, ← no_errors]
  omega

#print axioms run_state
#print axioms accepts
#print axioms mask
#print axioms word_bound
#print axioms tag_columns
#print axioms rows
#print axioms no_errors
#print axioms fits
#print axioms certified

end glean.records

namespace glean.sites

open leanonme.cavity_core

-- source/core/18-nodes.glean. each one-based token has a branch and
-- a 32-bit exclusive end. the first trace word immediately follows.
variable (a n : Nat)

def site (i : Nat) := (a + 4124 - 2) + i * 2
def trace_start := a + 4124 + n * 2

theorem layout {i : Nat} (lo : 1 ≤ i) (hi : i ≤ n) :
    site a i = a + 4124 + (i - 1) * 2 ∧
    site a i + 2 = site a (i+1) ∧
    site a i + 1 < trace_start a n ∧
    site a (n+1) = trace_start a n := by
  unfold site trace_start
  omega

theorem unique_site {p : Nat} (lo : a + 4124 ≤ p) (hi : p < trace_start a n) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ (p = site a i ∨ p = site a i + 1) ∧
    ∀ j, p = site a j ∨ p = site a j + 1 → j = i := by
  refine ⟨(p - (a + 4124)) / 2 + 1, ?_⟩
  unfold site trace_start at *
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro j hj
  omega

-- pre and op are the prefix and infix offsets obtained from the token.
-- zero selects the failure routine. the stored end disambiguates unary
-- and binary uses of the same spelling without a second precedence pass.
def choose (pre op m : Nat) :=
  let t := pre * (if m ≠ 0 then 1 else 0) + op * (if m = 0 then 1 else 0)
  t + 1775 * (if t = 0 then 1 else 0)

theorem selected (pre op m : Nat) :
    choose pre op m =
      if m = 0 then (if op = 0 then 1775 else op) else (if pre = 0 then 1775 else pre) := by
  by_cases hm : m = 0
  · by_cases ho : op = 0 <;> simp [choose, hm, ho]
  · by_cases hp : pre = 0 <;> simp [choose, hm, hp]

def opcode (pc dest : Nat) :=
  335544320 ||| (((dest : Int) - pc) % 67108864).toNat

def destination (pc w : Nat) : Int :=
  let bits : Int := (w % 67108864 : Nat)
  (pc : Int) + if bits < 33554432 then bits else bits - 67108864

theorem op_bits (d : Nat) (bound : d < 2^26) :
    (335544320 ||| d) / 67108864 = 5 ∧ (335544320 ||| d) % 67108864 = d := by
  have h : 335544320 ||| d = 335544320 + d :=
    (Nat.two_pow_add_eq_or_of_lt bound 5).symm
  rw [h]
  omega

theorem branch (pc dest : Nat) (hl : pc ≤ dest + 33554432)
    (hr : dest < pc + 33554432) :
    opcode pc dest / 67108864 = 5 ∧ destination pc (opcode pc dest) = dest := by
  let d := (((dest : Int) - pc) % 67108864).toNat
  have h := op_bits d (by unfold d; omega)
  unfold opcode
  refine ⟨h.1, ?_⟩
  unfold destination
  rw [h.2]
  dsimp only [d]
  split <;> omega

def jump (i offset : Nat) := opcode (site a i) (a + offset)
def decode (i w : Nat) := destination (site a i) w

theorem target {i offset : Nat} (hi : i ≤ n) (ha : offset < 4124)
    (hr : 4124 + n * 2 ≤ 33554432) :
    jump a i offset / 67108864 = 5 ∧
    decode a i (jump a i offset) = a + offset := by
  rw [← Int.natCast_add]
  exact branch (site a i) (a + offset) (by unfold site; omega) (by unfold site; omega)

-- adr uses a signed high field and two zero low bits for word addresses.
def adr (h rd : Nat) := (268435456 ||| (h <<< 5)) ||| rd

theorem address {h rd : Nat} (hh : h < 262144) (hd : rd < 32) :
    adr h rd % 32 = rd ∧ adr h rd / 32 % 524288 = h ∧ adr h rd / 16777216 = 16 := by
  have a₁ : 268435456 ||| (h <<< 5) = 268435456 + h * 32 := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 24) (b := h * 32) (by omega) 16).symm
  have a₂ : (268435456 + h * 32) ||| rd = 268435456 + h * 32 + rd := by
    rw [show 268435456 + h * 32 = 2^5 * (8388608 + h) by omega]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 5) hd _).symm
  unfold adr
  rw [a₁, a₂]
  omega

theorem site_address {pc : Nat} (hpc : pc = 985 ∨ pc = 1201) (i : Nat) :
    let w := adr (a + 4122 - (a + pc)) 9
    w % 32 = 9 ∧ a + pc + (w / 32 % 524288) + i * 2 = site a i := by
  intro w
  have ha := address (h := a + 4122 - (a + pc)) (rd := 9) (by omega) (by decide)
  refine ⟨ha.1, ?_⟩
  unfold w site
  rw [ha.2.1]
  omega

-- opentry changes a forward branch at c+2 into adr x27 at c+1.
-- its one-word adjustment must preserve the arithmetic destination.
theorem relocate {c dest : Nat} (lo : c + 2 ≤ dest) (hi : dest < 4124) :
    let g := 335544320 ||| (dest - (c+2))
    let w := adr ((g &&& 524287) + 1) 27
    w % 32 = 27 ∧ a + c + 1 + (w / 32 % 524288) = a + dest := by
  intro g w
  have hg : g = 335544320 + (dest - (c+2)) :=
    (Nat.two_pow_add_eq_or_of_lt (i := 26) (b := dest - (c+2)) (by omega) 5).symm
  have mask : g &&& 524287 = dest - (c+2) := by
    rw [show 524287 = 2^19 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have ha := address (h := (g &&& 524287) + 1) (rd := 27) (by omega) (by decide)
  refine ⟨ha.1, ?_⟩
  unfold w
  rw [ha.2.1, mask]
  omega

-- a continuation returns exactly when its cursor equals the saved end.
-- a cursor past the end is an error. a smaller cursor names another site.
inductive outcome where
  | done
  | more
  | bad

def resume_at (pos m : Nat) :=
  if pos = m then outcome.done else if m < pos then outcome.bad else outcome.more

theorem stop {i m pos : Nat} (hi : i < m) (hm : m ≤ n + 1)
    (hr : 4124 + n * 2 ≤ 33554432) (hp : i < pos) :
    (resume_at pos (m % 4294967296) = .done ↔ pos = m) ∧
    (resume_at pos (m % 4294967296) = .bad ↔ m < pos) ∧
    (resume_at pos (m % 4294967296) = .more → 1 ≤ pos ∧ pos ≤ n ∧ m - pos < m - i) := by
  rw [Nat.mod_eq_of_lt (show m < 4294967296 by omega)]
  unfold resume_at
  split
  · simp_all
  · split <;> simp_all <;> omega

-- lifting a resolved helper to its emitted site preserves all observations
-- and keeps the generation shared for every lawful helper implementation.
theorem lowering {i pre op m : Nat} (hi : i ≤ n) (hp : pre < 4124) (ho : op < 4124)
    (hm : m = 0 ∨ (i < m ∧ m ≤ n + 1)) (hr : 4124 + n * 2 ≤ 33554432)
    (resolve : Int → Nat → cavity_transition) (s : unified_cavity) (hc : cavity_confined s) :
    let offset := choose pre op m
    let t := resolve (decode a i (jump a i offset)) (m % 4294967296)
    t.fwd s = (resolve (a + offset) m).fwd s ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s := by
  intro offset t
  have hv : offset < 4124 := by
    unfold offset
    rw [selected]
    split <;> split <;> omega
  refine ⟨?_, t.h_preserves_confinement s hc, t.h_left_inv s⟩
  unfold t
  rw [(target a n hi hv hr).2, Nat.mod_eq_of_lt (show m < 4294967296 by omega)]

#print axioms layout
#print axioms unique_site
#print axioms selected
#print axioms op_bits
#print axioms branch
#print axioms target
#print axioms address
#print axioms site_address
#print axioms relocate
#print axioms stop
#print axioms lowering

end glean.sites

namespace glean.nesting

open leanonme.cavity_core

-- fix the prefix of cross in checks/cursor.glean through the xor update,
-- surround child[1] with i opening and j closing parentheses, then fix the
-- rest of the source. this family needs an unbounded signed difference.
def balance (i j : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ 0 ((i : Int) - j) 0

theorem matched (i j : Nat) (s : unified_cavity) (hc : cavity_confined s) :
    let t := balance i j
    ((t.fwd s).signed_phase = s.signed_phase ↔ i = j) ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s := by
  intro t
  refine ⟨?_, t.h_preserves_confinement s hc, t.h_left_inv s⟩
  change (s.signed_phase + ((i : Int) - j) = s.signed_phase ↔ i = j)
  omega

-- among the first k+1 prefixes two occupy the same one of k states.
-- if the first state never recurs, remove it and use the induction step.
theorem collide (k : Nat) (f : Nat → Nat) (hf : ∀ i ≤ k, f i < k) :
    ∃ i j, i < j ∧ j ≤ k ∧ f i = f j := by
  induction k generalizing f with
  | zero => have := hf 0 (by decide)
            omega
  | succ k ih =>
    by_cases h : ∃ i ≤ k, f (i+1) = f 0
    · obtain ⟨i,hi,he⟩ := h
      exact ⟨0,i+1,by omega,by omega,he.symm⟩
    · have different : ∀ i ≤ k, f (i+1) ≠ f 0 :=
        fun i hi he => h ⟨i,hi,he⟩
      let g := fun i => if f (i+1) < f 0 then f (i+1) else f (i+1) - 1
      have hg : ∀ i ≤ k, g i < k := by
        intro i hi
        have hzero := hf 0 (by omega)
        have di := different i hi
        have := hf (i+1) (by omega)
        unfold g
        split <;> omega
      obtain ⟨i,j,hij,hj,he⟩ := ih g hg
      refine ⟨i+1,j+1,by omega,by omega,?_⟩
      have di := different i (by omega)
      have dj := different j hj
      unfold g at he
      split at he <;> split at he <;> omega

-- any deterministic recognizer induces state i after i opens, and
-- suffix q j for the same fixed operand and j closing parentheses.
-- one suffix distinguishes two prefixes which reached the same state.
theorem beyond_finite (k : Nat) (state : Nat → Fin k) (suffix : Fin k → Nat → Prop)
    (s : unified_cavity) (hc : cavity_confined s) :
    ¬ (∀ i j, suffix (state i) j ↔ ((balance i j).fwd s).signed_phase = s.signed_phase) := by
  intro exact_test
  obtain ⟨i,j,hij,_,he⟩ := collide k (fun x => (state x).val) (fun x _ => (state x).isLt)
  have same : state i = state j := Fin.ext he
  have yes : suffix (state i) i := (exact_test i i).mpr ((matched i i s hc).1.mpr rfl)
  rw [same] at yes
  have := (matched j i s hc).1.mp ((exact_test j i).mp yes)
  omega

#print axioms matched
#print axioms collide
#print axioms beyond_finite

end glean.nesting
