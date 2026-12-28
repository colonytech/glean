import cavity_core

/-!
dynamic activation storage in source/core/17-machine.glean.
offsets are mathematical byte distances. a segment reserves its low page
for the longest path between stack probes. the machine checks arithmetic
and allocation before publishing the new segment.
-/
namespace glean.depth

open leanonme.cavity_core

def reserve (n : Nat) := 32 + 16 * ((n + 1) / 2)

def activate (n : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ (reserve n) 1 0

theorem restore (n : Nat) (s : unified_cavity) (h : cavity_confined s) :
    let t := activate n
    (t.fwd s).light_accum = s.light_accum + reserve n ∧
    (t.fwd s).signed_phase = s.signed_phase + 1 ∧
    cavity_confined (t.fwd s) ∧ (t.fwd s).exterior_history_bytes = 0 ∧
    t.rev (t.fwd s) = s ∧ t.fwd (t.rev s) = s := by
  intro t
  have hc := t.h_preserves_confinement s h
  exact ⟨rfl, rfl, hc, hc.2.2, t.h_left_inv s, t.h_right_inv s⟩

-- indices in a frame never alias its saved predecessor or another argument.
theorem aligned (n : Nat) : reserve n % 16 = 0 := by unfold reserve; omega
theorem room (i j n : Nat) (hi : i < j) (hj : j < n) :
    32 ≤ 32 + 8*i ∧ 32 + 8*i + 8 ≤ 32 + 8*j ∧
    32 + 8*j + 8 ≤ reserve n := by unfold reserve; omega

def provision (available n : Nat) :=
  if available ≥ 4096 + reserve n then available else 1048576 + reserve n

theorem guarded (available n : Nat) :
    4096 + reserve n ≤ provision available n := by
  unfold provision
  split <;> omega

theorem no_fixed_frame (cap : Nat) (s : unified_cavity) :
    ∃ n, ((activate n).fwd s).light_accum > s.light_accum + cap := by
  refine ⟨cap+1, ?_⟩
  change s.light_accum + (reserve (cap+1) : Int) > _
  unfold reserve
  omega

-- storage for live bindings and remappings doubles only on demand.
def capacity (bytes need : Nat) := if bytes < need then 2 * bytes else bytes
theorem append_row (bytes width used : Nat) (hw : width ≤ bytes) (hu : used ≤ bytes) :
    used + width ≤ capacity bytes (used+width) := by
  unfold capacity
  split <;> omega

def extend (old : Nat → Nat) (used : Nat) (i : Nat) :=
  if i < used then old i else 0

theorem preserved (old : Nat → Nat) (used i : Nat) (hi : i < used) :
    extend old used i = old i := by simp [extend, hi]

-- a key lookup along a bucket chain validates both halves before returning.
def insert (old : Nat → Nat → Nat) (key address value : Nat) (k a : Nat) :=
  if key = k ∧ address = a then value else old k a

theorem stable (old : Nat → Nat → Nat) (key address value k a : Nat)
    (h : key ≠ k ∨ address ≠ a) :
    insert old key address value k a = old k a := by
  unfold insert
  split <;> simp_all

-- wide register shapes use the resolved extents indexed from the name token.
def dimension (first i : Nat) := first + i
theorem token_order (first i j : Nat) (h : i < j) :
    dimension first i < dimension first j := by unfold dimension; omega
theorem row_major (total previous extent i : Nat) (h : previous < total)
    (hi : i < extent) : previous * extent + i < total * extent := by
  have hle := Nat.mul_le_mul_right extent (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hle
  omega

def counter (start count i : Nat) (back : Bool) :=
  start + if back then count - i - 1 else i

theorem reverse_count (start count i : Nat) (h : i < count) :
    counter start count (count-i-1) true = counter start count i false := by
  simp [counter]
  omega

-- the reference counts only open recursive functions, after argument evaluation.
def opened (depth : Nat) (recursive : Bool) := if recursive then depth+1 else depth
theorem brim (depth : Nat) (h : depth ≤ 1048576) (r : Bool) :
    opened depth r > 1048576 ↔ r = true ∧ depth = 1048576 := by
  cases r <;> simp [opened] <;> omega

#print axioms restore
#print axioms aligned
#print axioms room
#print axioms guarded
#print axioms no_fixed_frame
#print axioms append_row
#print axioms preserved
#print axioms stable
#print axioms token_order
#print axioms row_major
#print axioms reverse_count
#print axioms brim
end glean.depth

namespace glean.depth

-- a work queue starts with the root alone. new entries have a witness
-- edge from an already reachable node. when exhausted its visited set
-- is closed, so testing processed outgoing edges is exact.
inductive path (edge : Nat → Nat → Prop) (root : Nat) : Nat → Prop where
  | here : path edge root root
  | step {x y} : path edge root x → edge x y → path edge root y

theorem classification (edge : Nat → Nat → Prop) (root : Nat) (seen : Nat → Prop)
    (start : seen root) (sound : ∀ i, seen i → path edge root i)
    (closed : ∀ i j, seen i → edge i j → seen j) :
    (∃ i, seen i ∧ edge i root) ↔ (∃ i, path edge root i ∧ edge i root) := by
  constructor
  · rintro ⟨i, hi, e⟩
    exact ⟨i, sound i hi, e⟩
  · rintro ⟨i, hi, e⟩
    refine ⟨i, ?_, e⟩
    clear e
    induction hi with
    | here => exact start
    | step _ h ih => exact closed _ _ ih h

#print axioms classification
end glean.depth

namespace glean.depth

open leanonme.cavity_core

-- the port probe copies the path into the remaining bytes of the vm
-- lane. a character count cannot bound its encoded byte length.
def scratch (lane : Nat) := lane - 2048
theorem path_copy (lane n i : Nat) (h : n < scratch lane) (hi : i ≤ n) :
    2048 + i < lane := by unfold scratch at h; omega

-- show that limiting a component to 255 bytes loses encodable names.
theorem multibyte (n : Nat) (h : 128 ≤ n) (k : n ≤ 255) :
    255 < 2*n ∧ 2*n < scratch 4096 := by unfold scratch; omega

-- writes consume a chunk at a time. the partial-write loop can only
-- shorten the pending suffix, even when a plane spans many chunks.
def chunk (left : Nat) := min left 65536
theorem chunks (left sent : Nat) (h : 0 < sent) (k : sent ≤ chunk left) :
    left - sent < left ∧ left - sent + sent = left ∧ sent ≤ 65536 := by
  unfold chunk at k
  omega

def crossing (sent : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ sent 0 0
theorem unbroken (sent : Nat) (s : unified_cavity) (h : cavity_confined s) :
    let t := crossing sent
    (t.fwd s).light_accum = s.light_accum + sent ∧
    cavity_confined (t.fwd s) ∧ (t.fwd s).exterior_history_bytes = 0 ∧
    t.rev (t.fwd s) = s ∧ t.fwd (t.rev s) = s := by
  intro t
  have hc := t.h_preserves_confinement s h
  exact ⟨rfl, hc, hc.2.2, t.h_left_inv s, t.h_right_inv s⟩

#print axioms path_copy
#print axioms multibyte
#print axioms chunks
#print axioms unbroken
end glean.depth
