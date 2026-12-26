import quantum_index

namespace Glean.Quantum.AddressPath

open NatLimbs leanonme.cavity_core leanonme.intent_header

/-! an address is a public canonical limb sequence. its path is an interior
coordinate. the particle carries only a single fragment, without a saved trail. -/

def radix : Nat := base + 1

def child (parent : Nat) (word : UInt64) : Nat := word.toNat + 1 + radix * parent

private theorem radix_positive : 0 < radix := by decide

private theorem edge_bound (word : UInt64) : word.toNat + 1 < radix := by
  change word.toNat + 1 < 2 ^ 64 + 1
  exact Nat.succ_lt_succ word.toFin.isLt

theorem parent_child (parent : Nat) (word : UInt64) : child parent word / radix = parent := by
  unfold child
  rw [Nat.add_mul_div_left _ _ radix_positive, Nat.div_eq_of_lt (edge_bound word), Nat.zero_add]

theorem word_child (parent : Nat) (word : UInt64) : (child parent word % radix) - 1 = word.toNat := by
  unfold child
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (edge_bound word), Nat.add_sub_cancel]

theorem child_positive (parent : Nat) (word : UInt64) : 0 < child parent word := by
  unfold child
  omega

private def reversed_vertex : List UInt64 → Nat
  | [] => 0
  | word :: low => child (reversed_vertex low) word

def vertex (path : List UInt64) : Nat := reversed_vertex path.reverse

theorem vertex_append (path : List UInt64) (word : UInt64) :
    vertex (path ++ [word]) = child (vertex path) word := by
  unfold vertex
  rw [List.reverse_append]
  rfl

private theorem reversed_vertex_injective {a b : List UInt64} (same : reversed_vertex a = reversed_vertex b) :
    a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons w rest =>
      change 0 = child (reversed_vertex rest) w at same
      exact False.elim ((Nat.ne_of_gt (child_positive _ _)) same.symm)
  | cons w rest ih =>
    cases b with
    | nil =>
      change child (reversed_vertex rest) w = 0 at same
      exact False.elim ((Nat.ne_of_gt (child_positive _ _)) same)
    | cons v other =>
      change child (reversed_vertex rest) w = child (reversed_vertex other) v at same
      have parents := congrArg (fun node => node / radix) same
      rw [parent_child, parent_child] at parents
      have words := congrArg (fun node => node % radix - 1) same
      rw [word_child, word_child] at words
      rw [UInt64.toNat_inj.mp words, ih parents]

theorem vertex_injective {a b : List UInt64} (same : vertex a = vertex b) : a = b := by
  have reversed : a.reverse = b.reverse := reversed_vertex_injective same
  simpa only [List.reverse_reverse] using congrArg List.reverse reversed

def words (value : Nat) : List UInt64 := as_words (encode value)

def node (value : Nat) : Nat := vertex (words value)

theorem node_injective {a b : Nat} (same : node a = node b) : a = b := by
  have paths : words a = words b := vertex_injective same
  have raw := congrArg (fun path : List UInt64 => decode (path.map UInt64.toNat)) paths
  simpa only [words, natural_word_roundtrip] using raw

theorem paths_separate {a b : Nat} (different : a ≠ b) : node a ≠ node b :=
  fun same => different (node_injective same)

theorem zero_and_word_boundary_separate : node 0 ≠ node base :=
  paths_separate (Nat.ne_of_lt base_positive)

def fragment (value index : Nat) : UInt64 := (words value)[index]?.getD 0

theorem fragment_read (value index : Nat) : fragment value index = NatLimbs.read (encode value) index := by
  unfold fragment words as_words NatLimbs.read
  rw [List.getElem?_map]
  cases (encode value)[index]? <;> rfl

def prefix_vertex (value count : Nat) : Nat := vertex ((words value).take count)

theorem prefix_child (value index : Nat) (admitted : index < (words value).length) :
    prefix_vertex value (index + 1) = child (prefix_vertex value index) (fragment value index) := by
  have found : fragment value index = (words value)[index] := by
    simp [fragment, List.getElem?_eq_getElem admitted]
  unfold prefix_vertex
  rw [← List.take_append_getElem admitted, vertex_append, found]

private def exchange (left right value : Nat) : Nat :=
  if value = left then right else if value = right then left else value

private theorem exchange_twice (left right value : Nat) :
    exchange left right (exchange left right value) = value := by
  by_cases same : left = right
  · subst right
    by_cases hit : value = left <;> simp_all [exchange]
  · have reversed : right ≠ left := Ne.symm same
    by_cases hit : value = left
    · subst value
      simp_all [exchange]
    · by_cases hit' : value = right <;> simp_all [exchange]

private def exchange_offset (left right : Nat) (state : unified_cavity) : unified_cavity :=
  { state with pbit_offset := exchange left right state.pbit_offset }

private theorem exchange_offset_twice (left right : Nat) (state : unified_cavity) :
    exchange_offset left right (exchange_offset left right state) = state := by
  cases state
  simp [exchange_offset, exchange_twice]

def head (word : UInt64) : Glean.Address := contract_carrier word 0

/-- move through the coupled cavity and exchange the two exact interior positions. -/
def edge_step (previous : Glean.Address) (parent : Nat) (word : UInt64) : cavity_transition :=
  let move := Glean.move previous (head word)
  let exchange_coord := exchange_offset parent (child parent word)
  { fwd := fun s => exchange_coord (move.fwd s)
    rev := fun s => move.rev (exchange_coord s)
    h_left_inv := fun s => by
      dsimp only [exchange_coord]
      rw [exchange_offset_twice, move.h_left_inv]
    h_right_inv := fun s => by
      dsimp only [exchange_coord]
      rw [move.h_right_inv, exchange_offset_twice]
    h_preserves_confinement := fun s h => move.h_preserves_confinement s h }

theorem edge_offset (previous : Glean.Address) (parent : Nat) (word : UInt64) (entry : unified_cavity)
    (at_parent : entry.pbit_offset = parent) :
    ((edge_step previous parent word).fwd entry).pbit_offset = child parent word := by
  change exchange parent (child parent word) entry.pbit_offset = child parent word
  simp [exchange, at_parent]

theorem edge_head (previous : Glean.Address) (parent : Nat) (word : UInt64) (entry : unified_cavity)
    (at_previous : entry.particle = previous) :
    ((edge_step previous parent word).fwd entry).particle = head word := by
  change ((Glean.move previous (head word)).fwd entry).particle = head word
  rw [← at_previous]
  exact Glean.follow entry (head word)

def preceding_head (value : Nat) (start : Glean.Address) (index : Nat) : Glean.Address :=
  if index = 0 then start else head (fragment value (index - 1))

def instruction (value : Nat) (start : Glean.Address) (index : Nat) : cavity_transition :=
  edge_step (preceding_head value start index) (prefix_vertex value index) (fragment value index)

def descend (value count : Nat) (start : Glean.Address) : cavity_transition :=
  glean.quantum_return.cavity_word count (fun i => instruction value start i.val)

theorem descent_prefix (value count : Nat) (admitted : count ≤ (words value).length)
    (entry : unified_cavity) (at_root : entry.pbit_offset = 0) :
    let next := (descend value count entry.particle).fwd entry
    next.pbit_offset = prefix_vertex value count ∧
      next.particle = preceding_head value entry.particle count := by
  induction count with
  | zero =>
    exact ⟨at_root, rfl⟩
  | succ count ih =>
    have bounded : count < (words value).length := by omega
    let earlier := (descend value count entry.particle).fwd entry
    have previous : earlier.pbit_offset = prefix_vertex value count ∧
        earlier.particle = preceding_head value entry.particle count := ih (by omega)
    change ((instruction value entry.particle count).fwd earlier).pbit_offset =
        prefix_vertex value (count + 1) ∧
      ((instruction value entry.particle count).fwd earlier).particle =
        preceding_head value entry.particle (count + 1)
    constructor
    · rw [prefix_child value count bounded]
      exact edge_offset _ _ _ _ previous.1
    · simpa [instruction, preceding_head] using edge_head _ _ _ _ previous.2

theorem descent_visit_return (value : Nat) (entry : unified_cavity) (at_root : entry.pbit_offset = 0) :
    let walk := descend value (words value).length entry.particle
    (walk.fwd entry).pbit_offset = node value ∧
      walk.rev (walk.fwd entry) = entry ∧ walk.fwd (walk.rev entry) = entry ∧
      (cavity_confined entry → cavity_confined (walk.fwd entry)) := by
  dsimp only
  have reached := (descent_prefix value (words value).length (Nat.le_refl _) entry at_root).1
  have path : prefix_vertex value (words value).length = node value := by simp [prefix_vertex, node]
  exact ⟨reached.trans path, (descend _ _ _).h_left_inv entry, (descend _ _ _).h_right_inv entry,
    (descend _ _ _).h_preserves_confinement entry⟩

/-- a missing edge has no owners. after taking one visit, its first owner
    recovers the allocation decision and the preceding extent. -/
theorem visit_recovers_allocation (occupied owners : Nat) :
    let next_owners := owners + 1
    let next_occupied := occupied + (if owners = 0 then 1 else 0)
    (next_owners = 1 ↔ owners = 0) ∧
      next_occupied - (if next_owners = 1 then 1 else 0) = occupied ∧ next_owners - 1 = owners := by
  dsimp only
  simp [Nat.add_sub_cancel]

#print axioms parent_child
#print axioms word_child
#print axioms node_injective
#print axioms zero_and_word_boundary_separate
#print axioms fragment_read
#print axioms descent_prefix
#print axioms descent_visit_return
#print axioms visit_recovers_allocation

end Glean.Quantum.AddressPath
