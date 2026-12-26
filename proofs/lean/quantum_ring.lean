import quantum_coeff

namespace Glean.Quantum.Cyclotomic

open leanonme.cavity_core

/-- the element w - w^3 in the native four-coordinate basis. -/
def root_two : Amp := ⟨0, 1, 0, -1⟩

def lift_root (x : Amp) : Amp := root_two.mul x

def root_reducible (x : Amp) : Prop :=
  (x.a + x.c) % 2 = 0 ∧ (x.b + x.d) % 2 = 0

theorem lift_root_coordinates (x : Amp) :
    lift_root x = ⟨x.b - x.d, x.a + x.c, x.b + x.d, x.c - x.a⟩ := by
  rcases x with ⟨a, b, c, d⟩
  simp [lift_root, root_two, Amp.mul, Int.sub_eq_add_neg, Int.add_comm]

theorem lift_is_reducible (x : Amp) : root_reducible (lift_root x) := by
  rw [lift_root_coordinates]
  simp only [root_reducible]
  constructor <;> omega

theorem ease_lift_root (x : Amp) : (lift_root x).eased = x := by
  rcases x with ⟨a, b, c, d⟩
  rw [lift_root_coordinates]
  simp only [Amp.eased]
  congr 1 <;> omega

theorem lift_root_ease (x : Amp) (exact_division : root_reducible x) :
    lift_root x.eased = x := by
  rcases x with ⟨a, b, c, d⟩
  rcases exact_division with ⟨even_ac, even_bd⟩
  rw [lift_root_coordinates]
  simp only [Amp.eased] at *
  congr 1 <;> omega

theorem reducible_iff (x : Amp) : root_reducible x ↔ ∃ y, lift_root y = x := by
  constructor
  · intro h
    exact ⟨x.eased, lift_root_ease x h⟩
  · rintro ⟨y, rfl⟩
    exact lift_is_reducible y

theorem born_in_basis (x : Amp) :
    x.mul x.conj = ⟨x.likelihood.1, x.likelihood.2, 0, -x.likelihood.2⟩ := by
  rcases x with ⟨a, b, c, d⟩
  simp only [Amp.mul, Amp.conj, Amp.likelihood]
  congr 1 <;> grind

theorem lifted_born (x : Amp) :
    (lift_root x).likelihood = (2 * x.likelihood.1, 2 * x.likelihood.2) := by
  rw [lift_root_coordinates]
  simp only [Amp.likelihood]
  congr 1 <;> grind

/-- exact cross-products for both coordinates of the born weight. -/
theorem ease_preserves_born (x : Amp) (weight : Int) (exact_division : root_reducible x)
    (even_weight : weight % 2 = 0) (positive_weight : 0 < weight) :
    0 < weight / 2 ∧
      x.likelihood.1 * (weight / 2) = x.eased.likelihood.1 * weight ∧
      x.likelihood.2 * (weight / 2) = x.eased.likelihood.2 * weight := by
  have scaled : x.likelihood = (2 * x.eased.likelihood.1, 2 * x.eased.likelihood.2) :=
    (congrArg Amp.likelihood (lift_root_ease x exact_division).symm).trans (lifted_born _)
  have halve : weight = 2 * (weight / 2) := by omega
  refine ⟨by omega, ?_, ?_⟩
  · have rational := congrArg Prod.fst scaled
    change x.likelihood.1 = 2 * x.eased.likelihood.1 at rational
    rw [rational]
    calc
      2 * x.eased.likelihood.1 * (weight / 2) = x.eased.likelihood.1 * (2 * (weight / 2)) := by grind
      _ = x.eased.likelihood.1 * weight := by rw [← halve]
  · have radical := congrArg Prod.snd scaled
    change x.likelihood.2 = 2 * x.eased.likelihood.2 at radical
    rw [radical]
    calc
      2 * x.eased.likelihood.2 * (weight / 2) = x.eased.likelihood.2 * (2 * (weight / 2)) := by grind
      _ = x.eased.likelihood.2 * weight := by rw [← halve]

def lift_roots (x : Amp) : Nat → Amp
  | 0 => x
  | n + 1 => lift_root (lift_roots x n)

theorem repeated_born (x : Amp) (n : Nat) :
    (lift_roots x n).likelihood = (2 ^ n * x.likelihood.1, 2 ^ n * x.likelihood.2) := by
  induction n with
  | zero => simp [lift_roots]
  | succ n ih =>
    rw [lift_roots, lifted_born, ih, Int.pow_succ]
    simp only [Int.mul_assoc, Int.mul_left_comm]

theorem normalized_return (x : Amp) (n : Nat) :
    let grown := lift_roots x (n + 1)
    grown.eased = lift_roots x n ∧
      (2 ^ (n + 1) : Int) / 2 = 2 ^ n := by
  refine ⟨ease_lift_root _, ?_⟩
  rw [Int.pow_succ]
  omega

/-- each numerator coordinate can be read through the signed limb representation. -/
def coordinate (x : Amp) (which : Fin 4) : Int :=
  match which.val with
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | _ => x.d

def retained (x : Amp) (which : Fin 4) : Coeff.Signed := Coeff.pack (coordinate x which)

theorem retained_value (x : Amp) (which : Fin 4) :
    Coeff.value (retained x which) = coordinate x which := Coeff.value_pack _

theorem retained_root_word (x : Amp) (which : Fin 4) (position : Nat) (entry : unified_cavity) :
    ∃ path : cavity_transition,
      let out := (path.fwd entry).particle
      out.w0.toNat + 2 ^ 32 * out.w1.toNat = (Coeff.word (retained (lift_root x) which) position).toNat ∧
        path.rev (path.fwd entry) = entry ∧
        path.fwd (path.rev entry) = entry ∧
        (cavity_confined entry → cavity_confined (path.fwd entry)) := by
  simpa only [Coeff.swap_reads] using
    Coeff.cavity_swapped_word (Coeff.pack 0) (retained (lift_root x) which) position entry

theorem retained_zero (which : Fin 4) :
    (retained Amp.zero which).limbs = [] ∧ (retained Amp.zero which).negative = false := by
  have zero : coordinate Amp.zero which = 0 := by
    unfold coordinate
    split <;> rfl
  unfold retained
  rw [zero]
  simp [Coeff.pack, Coeff.from_parts]

def retained_test_amp : Amp := ⟨2 ^ 128 + 3, 0, -(2 ^ 128 + 3), 0⟩

/-- the word readback uses the existing canonical signed representation on both signs. -/
def retained_test_readback : Bool :=
  let positive := retained retained_test_amp ⟨0, by decide⟩
  let negative := retained retained_test_amp ⟨2, by decide⟩
  let exposed := fun x => (List.range 4).map (fun position => (Coeff.word x position).toNat)
  decide (exposed positive = [3, 0, 1, 0]) && decide (exposed negative = [3, 0, 1, 0]) &&
    !positive.negative && negative.negative && (lift_root retained_test_amp).eased == retained_test_amp

#eval retained_test_readback

def eighth_turn : List Command :=
  [.shaped 1 1 1, .given 1 0 0 ⟨1, 0, 0, 0⟩, .given 1 1 1 ⟨0, 1, 0, 0⟩]

def ring_journey : List Command :=
  [.spans 8] ++ split ++ eighth_turn ++ [.lays 0 0 ⟨1, 0, 0, 0⟩, .weighed 1, .acts 0] ++
    List.replicate 4 (.acts 1) ++ [.acts 0]

theorem phase_cancels_one_address :
    let w := run {} ring_journey
    w.reads 1 0 = Amp.zero ∧ w.reads 1 1 = ⟨2, 0, 0, 0⟩ ∧ w.weight = 4 ∧
      w.weighs 1 0 0 0 = true ∧ w.weighs 1 1 4 0 = true ∧ w.whole = true := by decide

theorem first_ease_keeps_born :
    let w := run {} (ring_journey ++ [.eases])
    w.reads 1 0 = Amp.zero ∧ w.reads 1 1 = root_two ∧ w.weight = 2 ∧
      w.weighs 1 0 0 0 = true ∧ w.weighs 1 1 2 0 = true ∧ w.whole = true := by decide

theorem second_ease_keeps_born :
    let w := run {} (ring_journey ++ [.eases, .eases])
    w.reads 1 0 = Amp.zero ∧ w.reads 1 1 = ⟨1, 0, 0, 0⟩ ∧ w.weight = 1 ∧
      w.weighs 1 0 0 0 = true ∧ w.weighs 1 1 1 0 = true ∧ w.whole = true := by decide

theorem actual_gate_weight (w : World) (g n : Nat) :
    (run w (List.replicate n (.acts g))).weight = w.weight * (w.gate g).norm ^ n := by
  induction n generalizing w with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ]
    change (run (step w (.acts g)) (List.replicate n (.acts g))).weight =
      w.weight * (w.gate g).norm ^ (n + 1)
    rw [ih]
    simp [step, World.gate, Int.pow_succ, Int.mul_assoc, Int.mul_comm]

#print axioms lift_root_coordinates
#print axioms ease_lift_root
#print axioms lift_root_ease
#print axioms reducible_iff
#print axioms born_in_basis
#print axioms lifted_born
#print axioms ease_preserves_born
#print axioms repeated_born
#print axioms normalized_return
#print axioms retained_value
#print axioms retained_root_word
#print axioms retained_zero
#print axioms phase_cancels_one_address
#print axioms first_ease_keeps_born
#print axioms second_ease_keeps_born
#print axioms actual_gate_weight

end Glean.Quantum.Cyclotomic
