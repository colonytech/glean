import cavity_core

/-!
the wire writes one little-endian digit per byte and retains the original
field. within a frame, the checked input has two bytes for each source byte.
both directions test the remaining space before advancing the cursor.
storage sizes below are in i64 cells except where a width is given.
-/
namespace glean.frames
open leanonme.cavity_core

def decode : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => n % 256 + 256 * decode k (n / 256)

theorem length_exact (k n : Nat) (fits : n < 256 ^ k) : decode k n = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at fits
    simp [decode, show n = 0 by omega]
  | succ k ih =>
    rw [Nat.pow_succ] at fits
    rw [decode, ih _ (by omega)]
    omega

theorem full_field (n : Nat) (fits : n < 2 ^ 64) : decode 8 n = n :=
  length_exact 8 n (by omega)

theorem short_field_loses_data : decode 3 16777216 = decode 3 0 ∧
    decode 8 16777216 ≠ decode 8 0 := by decide

def payload_ok (total base width n : Nat) : Prop :=
  base ≤ total ∧ n ≤ (total - base) / width

theorem span (total base width n : Nat) (pos : 0 < width) :
    payload_ok total base width n ↔ base + n * width ≤ total := by
  unfold payload_ok
  rw [Nat.le_div_iff_mul_le pos]
  omega

theorem accesses (total base width n k byte : Nat) (pos : 0 < width)
    (ok : payload_ok total base width n) (hk : k < n) (hb : byte < width) :
    base + k * width + byte < total := by
  have finish := (span _ _ _ _ pos).mp ok
  have next := Nat.mul_le_mul_right width hk
  rw [Nat.succ_mul] at next
  omega

theorem malformed_length (total base width n : Nat) (pos : 0 < width)
    (o : total < base + n * width) : ¬ payload_ok total base width n :=
  fun ok => Nat.not_lt.mpr ((span _ _ _ _ pos).mp ok) o

theorem marked_pair (total base n k : Nat) (ok : payload_ok total base 2 n)
    (hk : k < n) : base + k * 2 + 1 < total :=
  accesses total base 2 n k 1 (by decide) ok hk (by decide)

-- a name contributes at least one byte, so the headers alone pay for
-- each member and the extra scanner newline. a terminal field has no name.
def cursor (name payload : Nat → Nat) (width : Nat) : Nat → Nat
  | 0 => 4
  | i+1 => cursor name payload width i + 16 + name i + payload i * width

def positions (payload : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => positions payload i + payload i + 1

theorem scanner_prefix (name payload : Nat → Nat) (i width : Nat)
    (w : 0 < width) :
    positions payload i + 15 * i + 4 ≤ cursor name payload width i := by
  induction i with
  | zero => simp [positions, cursor]
  | succ i ih =>
    rw [positions, cursor]
    have hn := Nat.mul_le_mul_left (payload i) w
    rw [Nat.mul_one] at hn
    omega

theorem terminal_read (name payload : Nat → Nat) (i width total : Nat)
    (w : 0 < width) (complete : cursor name payload width i + 8 ≤ total) :
    i < total / 16 + 1 ∧ positions payload i < total := by
  have hx := scanner_prefix name payload i width w
  have h : i ≤ positions payload i := by
    clear complete hx
    induction i with
    | zero => omega
    | succ i ih => rw [positions]; omega
  omega

theorem product_space (name payload : Nat → Nat) (i : Nat) :
    cursor name payload 2 i + 8 ≤ 2 * (cursor name payload 1 i + 8) := by
  induction i with
  | zero => simp [cursor]
  | succ i ih => rw [cursor, cursor]; omega

def token_space (cells start bytes pos next : Nat) : Prop :=
  start ≤ 8 * cells ∧ bytes ≤ 8 * cells - start ∧
  pos + 2 ≤ cells ∧ bytes ≤ cells - 2 - pos ∧
  next + 1 ≤ cells ∧ bytes ≤ cells - 1 - next

theorem token_space_exact (cells start bytes pos next : Nat) :
    token_space cells start bytes pos next ↔
    start + bytes ≤ 8 * cells ∧ pos + bytes + 1 < cells ∧ next + bytes < cells := by
  unfold token_space
  omega

theorem token_access (cells start bytes pos next k : Nat)
    (room : token_space cells start bytes pos next) (h : k < bytes) :
    start + k < 8 * cells ∧ pos + k + 1 < cells ∧ next + k < cells ∧
    pos + bytes + 1 < cells := by
  have hroom := (token_space_exact _ _ _ _ _).mp room
  omega

theorem row_space (cells base rows : Nat) :
    (base ≤ 2 * cells ∧ rows ≤ (2 * cells - base) / 10) ↔
    (base + 10 * rows) * 4 ≤ 8 * cells := by omega

theorem exceeds_old_limit (n : Nat) : ∃ cells,
    token_space cells 0 n 0 1 ∧ (0 + 10 * n) * 4 ≤ 8 * cells := by
  refine ⟨5 * n + 2, ?_, by omega⟩
  rw [token_space_exact]
  omega

-- account for the exact byte movement and a discrepancy separately.
def observed (expected advanced : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ (advanced : Int)
    ((advanced : Int) - (expected : Int)) 1

theorem observed_span (s : unified_cavity) (h : cavity_confined s)
    (expected advanced : Nat) :
    let t := observed expected advanced
    ((t.fwd s).signed_phase = s.signed_phase ↔ advanced = expected) ∧
    (t.fwd s).light_accum = s.light_accum + (advanced : Int) ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s := by
  intro t
  refine ⟨?_, rfl, t.h_preserves_confinement s h, t.h_left_inv s⟩
  change s.signed_phase + ((advanced : Int) - (expected : Int)) = s.signed_phase ↔ _
  omega

theorem missing_bytes (s : unified_cavity) (h : cavity_confined s)
    (k n : Nat) (short : k < n) :
    ((observed n k).fwd s).signed_phase ≠ s.signed_phase :=
  fun he => Nat.ne_of_lt short ((observed_span s h n k).1.mp he)

#print axioms length_exact
#print axioms full_field
#print axioms short_field_loses_data
#print axioms span
#print axioms accesses
#print axioms malformed_length
#print axioms marked_pair
#print axioms scanner_prefix
#print axioms terminal_read
#print axioms product_space
#print axioms token_space_exact
#print axioms token_access
#print axioms row_space
#print axioms exceeds_old_limit
#print axioms observed_span
#print axioms missing_bytes
-- a name escape uses phases 17, 18 and 19 while the original byte
-- width keeps both delimiters. the two-byte quotes have a common lead.
def name_phase (p c next : Nat) : Nat :=
  if p = 17 then 18 else if p = 18 then
    if c = 194 ∧ next = 187 then 19 else 18
  else if p = 19 then 0 else
    if c = 194 ∧ next = 171 then 17 else 0

def name_end (byte : Nat → Nat) : Nat → Nat
  | 0 => name_phase (name_phase 0 194 171) 171 (byte 0)
  | k+1 => name_phase (name_end byte k) (byte k) (byte (k+1))

theorem remains_quoted (byte : Nat → Nat) (n : Nat)
    (body : ∀ k, k < n → ¬ (byte k = 194 ∧ byte (k+1) = 187)) :
    name_end byte n = 18 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [name_end, ih (fun j h => body j (by omega))]
    simp [name_phase, body k (by omega)]

theorem first_close (byte : Nat → Nat) (n : Nat)
    (body : ∀ k, k < n → ¬ (byte k = 194 ∧ byte (k+1) = 187))
    (a : byte n = 194) (b : byte (n+1) = 187) :
    name_end byte (n+1) = 19 ∧ name_end byte (n+2) = 0 := by
  have q := remains_quoted byte n body
  simp [name_end, q, name_phase, a, b]

-- skip the completed delimiters. the same payload fold is used for
-- quoted and ordinary names, including arbitrary unicode code points.
def completed (fold : Nat → Nat → Nat) (p acc c : Nat) : Nat :=
  if p = 17 ∨ p = 19 then acc else fold acc c

theorem same_name (fold : Nat → Nat → Nat) (spelling : Nat → Nat) (initial : Nat) :
    completed fold 19 (spelling (completed fold 17 initial 171)) 187 = spelling initial := by
  simp [completed]

-- normalize the marker to lowercase. every run of separators must be
-- followed by a radix digit. consuming a separator leaves the value alone.
def digit (base c : Nat) : Prop :=
  (48 ≤ c ∧ c < 48 + min base 10) ∨
  (base = 16 ∧ ((65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102)))

def after_gap (base c : Nat) : Prop := c = 95 ∨ digit base c

def gap_run (base : Nat) (byte : Nat → Nat) (k : Nat) : Prop :=
  ∀ j, j < k → after_gap base (byte (j+1))

theorem separator_run (base : Nat) (byte : Nat → Nat) (n : Nat)
    (run : ∀ j, j ≤ n → byte j = 95) (last : byte (n+1) ≠ 95) :
    gap_run base byte (n+1) ↔ digit base (byte (n+1)) := by
  constructor
  · intro ok
    exact (ok n (by omega)).resolve_left last
  · intro h j hj
    by_cases he : j = n
    · subst j; exact Or.inr h
    · exact Or.inl (run _ (by omega))

theorem final_separator (base : Nat) : ¬ after_gap base 0 := by
  unfold after_gap digit
  omega

def number (base : Nat) (byte : Nat → Nat) (value : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let prev := number base byte value k
    if byte k = 95 then prev else prev * base + value (byte k)

theorem skip_run (base : Nat) (byte value : Nat → Nat) (start count : Nat)
    (gap : ∀ j, j < count → byte (start+j) = 95) :
    number base byte value (start+count) = number base byte value start := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, number]
    simpa only [gap n (by omega), ite_true] using ih (fun j hj => gap j (by omega))

theorem byte_width (s : unified_cavity) (h : cavity_confined s) (n : Nat) :
    let t := observed (n+4) (n+4)
    (t.fwd s).light_accum = s.light_accum + (↑(n+4) : Int) ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s :=
  (observed_span s h (n+4) (n+4)).2

#print axioms remains_quoted
#print axioms first_close
#print axioms same_name
#print axioms separator_run
#print axioms final_separator
#print axioms skip_run
#print axioms byte_width
end glean.frames

/-! The arm64 table prints most significant bit first. The image stores
the low word at the lower address. The linker moves the suffix in units
of 16384 bytes, leaving the prefix at its original address. -/
namespace glean.binary

def word (n : Nat) := (n % 4294967296, n / 4294967296)

theorem halves (n : Nat) (h : n < 18446744073709551616) :
    (word n).1 < 4294967296 ∧ (word n).2 < 4294967296 ∧
    (word n).1 + 4294967296 * (word n).2 = n := by
  unfold word
  dsimp
  omega

def page (n : Nat) := ((n + 16383) / 16384) * 16384

theorem layout (n : Nat) :
    n ≤ page n ∧ page n < n + 16384 ∧ page n % 16384 = 0 := by
  unfold page
  omega

def address (n i : Nat) := i + if i < 278528 then 0 else page n

theorem separate (n i j : Nat) (a : i < 278528) (b : 278528 ≤ j) :
    address n i < 278528 ∧ 278528 + n ≤ address n j := by
  have h := (layout n).1
  simp only [address, ite_eq_left a, ite_eq_right (Nat.not_lt.mpr b)]
  omega

theorem distinct (n i j : Nat) (h : i < j) : address n i < address n j := by
  unfold address
  split <;> split <;> omega

#print axioms halves
#print axioms layout
#print axioms separate
#print axioms distinct
/-- The port adapter supplies a byte count in cell zero. The adjacent
    command selector starts at zero. The same build law runs in both entries. -/
def dispatch {α : Type} (mode : Nat) (read ask program build : α → α) (state : α) : α :=
  let a := if 2 ≤ mode ∧ mode ≤ 4 then read state else state
  let b := if mode = 1 then ask a else a
  let c := if mode > 4 then program b else b
  if mode = 0 then build c else c

theorem port_entry {α : Type} (read ask program build : α → α) (s : α) :
    dispatch 0 read ask program build s = build s := by
  simp [dispatch]

theorem select_command {α : Type} (mode : Nat) (h : mode ≠ 0)
    (read ask program build : α → α) (s : α) :
    dispatch mode read ask program build s =
    (if mode = 1 then ask s else if mode ≤ 4 then read s else program s) := by
  by_cases one : mode = 1
  · subst mode
    simp [dispatch]
  · have two : 2 ≤ mode := by omega
    by_cases hi : mode ≤ 4
    · have nh : ¬mode > 4 := by omega
      simp [dispatch, h, one, two, hi, nh]
    · have gt : mode > 4 := by omega
      simp [dispatch, h, one, hi, gt]

#print axioms port_entry
#print axioms select_command

end glean.binary
