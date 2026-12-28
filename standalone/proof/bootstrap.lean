import cavity_core

/-!
the bootstrap uses a saturated width for lexical decisions. the numeric
payload is reduced modulo the word size. longer spellings are interned by
six bits per character. a child is identified by the first bit position
at which its edge was installed. zero represents the root and empty slots.
-/
namespace glean.bootstrap
open leanonme.cavity_core

def refuses (q width byte : Nat) (number more : Bool) : Prop :=
  (number = true ∧ (byte < 48 ∨ 57 < byte)) ∨
  (q = 6 ∧ ((number = false ∧ (9 ≤ width ∨
    (width = 7 ∧ byte ≠ 114) ∨ (width = 8 ∧ byte ≠ 115))) ∨
    (more = false ∧ width + 1 ≠ 9)))

theorem finite_decision (q width byte : Nat) (number more : Bool) :
    refuses q width byte number more ↔
    refuses (min q 7) (min width 9) byte number more := by
  unfold refuses
  simp only [show min q 7 = 6 ↔ q = 6 by omega,
    show 9 ≤ min width 9 ↔ 9 ≤ width by omega,
    show min width 9 = 7 ↔ width = 7 by omega,
    show min width 9 = 8 ↔ width = 8 by omega,
    show min width 9 + 1 ≠ 9 ↔ width + 1 ≠ 9 by omega]

theorem open_name (q width byte : Nat) (more : Bool) (h : q ≠ 6) :
    ¬ refuses q width byte false more := by
  simp [refuses, h]

theorem open_digit (q width byte : Nat) (more : Bool) (h : q ≠ 6)
    (lo : 48 ≤ byte) (hi : byte ≤ 57) :
    ¬ refuses q width byte true more := by
  simp [refuses, h]; omega

def decimal (digit : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => decimal digit i * 10 + digit i

def reduced (word : Nat) (digit : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => (reduced word digit i * 10 + digit i) % word

theorem word_value (word : Nat) (digit : Nat → Nat) (n : Nat) :
    reduced word digit n = decimal digit n % word := by
  induction n with
  | zero => simp [decimal, reduced]
  | succ i ih =>
    rw [decimal, reduced, ih, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [Nat.add_mod (decimal digit i * 10), Nat.mul_mod (decimal digit i)]

def letter (c : Nat) : Prop := (48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 122)
def symbol (c : Nat) := if c ≥ 97 then c - 87 else c - 48

theorem alphabet (a b : Nat) (ha : letter a) (hb : letter b) :
    symbol a < 36 ∧ (symbol a = symbol b ↔ a = b) := by
  unfold letter at ha hb
  unfold symbol
  split <;> split <;> omega

def digit_bit (x k : Nat) : Nat := (x / 2^k) % 2

theorem six (x y : Nat) (hx : x < 36) (hy : y < 36)
    (h : ∀ k < 6, digit_bit x k = digit_bit y k) : x = y := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  unfold digit_bit at *
  omega

def distinct (tree : Nat → Nat) : Prop :=
  ∀ i j, tree i ≠ 0 → tree i = tree j → i = j

def enter (tree : Nat → Nat) (slot stamp k : Nat) :=
  if k = slot ∧ tree slot = 0 then stamp else tree k

theorem retains (tree : Nat → Nat) (slot stamp k : Nat) (present : tree k ≠ 0) :
    enter tree slot stamp k = tree k := by
  unfold enter
  split
  · rename_i h
    exact False.elim (present (h.1.symm ▸ h.2))
  · rfl

theorem learns (tree : Nat → Nat) (slot stamp : Nat)
    (old : ∀ k, tree k < stamp) : enter tree slot stamp slot ≠ 0 := by
  have := old slot
  unfold enter
  split <;> simp_all <;> omega

theorem exact_insert (tree : Nat → Nat) (slot stamp : Nat) (ok : distinct tree)
    (old : ∀ k, tree k < stamp) : distinct (enter tree slot stamp) := by
  intro i j present same
  have hi := old i
  have hj := old j
  unfold enter at present same
  split at same <;> split at same
  · apply Eq.trans (b := slot) <;> simp_all
  · omega
  · omega
  · apply ok i j _ same
    split at present <;> simp_all

def route (tree bits : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tree (2 * route tree bits k + bits k)

def ready (tree bits : Nat → Nat) (n : Nat) : Prop :=
  ∀ k < n, route tree bits (k+1) ≠ 0

theorem terminal (tree x y : Nat → Nat) (ok : distinct tree)
    (bx : ∀ k, x k < 2) (by' : ∀ k, y k < 2) (m n : Nat)
    (left : ready tree x m) (right : ready tree y n)
    (same : route tree x m = route tree y n) :
    m = n ∧ ∀ i < m, x i = y i := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => exact False.elim (right n (by omega) same.symm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (left m (by omega) same)
    | succ n =>
      have present := left m (by omega)
      rw [route] at present
      rw [route, route] at same
      have slot := ok _ _ present same
      have lo := bx m
      have hi := by' n
      have prev := ih n (fun k h => left k (by omega))
        (fun k h => right k (by omega)) (by omega)
      obtain ⟨rfl, before⟩ := prev
      refine ⟨rfl, fun i h => ?_⟩
      by_cases e : i = m
      · subst i; omega
      · exact before i (by omega)

def tagged (id initial : Nat) : Nat := 2^56 + 256 * id + initial

theorem split_codes (id initial short : Nat) (packed : short < 2^56) :
    short < tagged id initial := by unfold tagged; omega

theorem equal_ids (a b i j : Nat) (hi : i < 256) (hj : j < 256)
    (h : tagged a i = tagged b j) : a = b ∧ i = j := by
  unfold tagged at h
  omega

theorem address_space (bytes pos node bit : Nat) (p : pos < bytes)
    (previous : node ≤ 6 * bytes) (b : bit < 2) :
    bytes + 2 + 2 * node + bit < 16 * (bytes + 1) ∧
    7 * bytes + pos + 2 < 16 * (bytes + 1) := by omega

def observed (wanted found : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ (found : Int)
    ((found : Int) - (wanted : Int)) 1

theorem no_merge (s : unified_cavity) (h : cavity_confined s)
    (a b : Nat) (diff : a ≠ b) :
    let t := observed a b
    (t.fwd s).signed_phase ≠ s.signed_phase ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s := by
  intro t
  refine ⟨?_, t.h_preserves_confinement s h, t.h_left_inv s⟩
  change s.signed_phase + ((b : Int) - (a : Int)) ≠ s.signed_phase
  omega

#print axioms finite_decision
#print axioms open_name
#print axioms open_digit
#print axioms word_value
#print axioms alphabet
#print axioms six
#print axioms retains
#print axioms learns
#print axioms exact_insert
#print axioms terminal
#print axioms split_codes
#print axioms equal_ids
#print axioms address_space
#print axioms no_merge
end glean.bootstrap
