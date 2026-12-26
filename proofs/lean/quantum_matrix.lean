import model

namespace Glean.Quantum.MatrixRoundtrip

/-! an algebraic lemma for the existing exact amplitude representation. matrices and
vectors are finite mathematical functions over the gate's ordered coordinates. -/

def real (n : Int) : Amp := ⟨n, 0, 0, 0⟩

def scale (n : Int) (x : Amp) : Amp := ⟨n * x.a, n * x.b, n * x.c, n * x.d⟩

theorem zero_add (x : Amp) : Amp.zero.add x = x := by
  cases x
  simp [Amp.zero, Amp.add]

theorem add_zero (x : Amp) : x.add Amp.zero = x := by
  cases x
  simp [Amp.zero, Amp.add]

theorem zero_mul (x : Amp) : Amp.zero.mul x = Amp.zero := by
  cases x
  simp [Amp.zero, Amp.mul]

theorem mul_zero (x : Amp) : x.mul Amp.zero = Amp.zero := by
  cases x
  simp [Amp.zero, Amp.mul]

theorem real_mul (n : Int) (x : Amp) : (real n).mul x = scale n x := by
  cases x
  simp [real, Amp.mul, scale]

theorem add_exchange (x y z w : Amp) :
    (x.add y).add (z.add w) = (x.add z).add (y.add w) := by
  cases x; cases y; cases z; cases w
  simp only [Amp.add, Amp.mk.injEq]
  grind

theorem mul_add (x y z : Amp) : x.mul (y.add z) = (x.mul y).add (x.mul z) := by
  cases x; cases y; cases z
  simp only [Amp.mul, Amp.add, Amp.mk.injEq]
  grind

theorem add_mul (x y z : Amp) : (x.add y).mul z = (x.mul z).add (y.mul z) := by
  cases x; cases y; cases z
  simp only [Amp.mul, Amp.add, Amp.mk.injEq]
  grind

theorem mul_assoc (x y z : Amp) : (x.mul y).mul z = x.mul (y.mul z) := by
  cases x; cases y; cases z
  simp only [Amp.mul, Amp.mk.injEq]
  grind

theorem mul_comm (x y : Amp) : x.mul y = y.mul x := by
  cases x; cases y
  simp only [Amp.mul, Amp.mk.injEq]
  grind

theorem conj_conj (x : Amp) : x.conj.conj = x := by
  cases x
  simp [Amp.conj]

theorem over_scale (n : Int) (x : Amp) (hn : n ≠ 0) : (scale n x).over n = x := by
  cases x
  simp [scale, Amp.over, Int.mul_ediv_cancel_left, hn]

def divisible (n : Int) (x : Amp) : Prop :=
  n ∣ x.a ∧ n ∣ x.b ∧ n ∣ x.c ∧ n ∣ x.d

theorem scale_over (n : Int) (x : Amp) (h : divisible n x) : scale n (x.over n) = x := by
  rcases h with ⟨ha, hb, hc, hd⟩
  cases x
  simp only [scale, Amp.over, Amp.mk.injEq]
  exact ⟨Int.mul_ediv_cancel_of_dvd ha, Int.mul_ediv_cancel_of_dvd hb,
    Int.mul_ediv_cancel_of_dvd hc, Int.mul_ediv_cancel_of_dvd hd⟩

def sum : (n : Nat) → (Fin n → Amp) → Amp
  | 0, _ => Amp.zero
  | n + 1, f => (f 0).add (sum n (fun i => f i.succ))

theorem sum_zero (n : Nat) : sum n (fun _ => Amp.zero) = Amp.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Amp.zero.add (sum n (fun _ => Amp.zero)) = Amp.zero
    rw [ih, add_zero]

theorem sum_add (n : Nat) (f g : Fin n → Amp) :
    sum n (fun i => (f i).add (g i)) = (sum n f).add (sum n g) := by
  induction n with
  | zero => exact (add_zero Amp.zero).symm
  | succ n ih =>
    change ((f 0).add (g 0)).add (sum n (fun i => (f i.succ).add (g i.succ))) =
      ((f 0).add (sum n (fun i => f i.succ))).add ((g 0).add (sum n (fun i => g i.succ)))
    rw [ih, add_exchange]

theorem mul_sum (n : Nat) (x : Amp) (f : Fin n → Amp) :
    x.mul (sum n f) = sum n (fun i => x.mul (f i)) := by
  induction n with
  | zero => exact mul_zero x
  | succ n ih =>
    change x.mul ((f 0).add (sum n (fun i => f i.succ))) =
      (x.mul (f 0)).add (sum n (fun i => x.mul (f i.succ)))
    rw [mul_add, ih]

theorem sum_mul (n : Nat) (x : Amp) (f : Fin n → Amp) :
    (sum n f).mul x = sum n (fun i => (f i).mul x) := by
  induction n with
  | zero => exact zero_mul x
  | succ n ih =>
    change ((f 0).add (sum n (fun i => f i.succ))).mul x =
      ((f 0).mul x).add (sum n (fun i => (f i.succ).mul x))
    rw [add_mul, ih]

theorem sum_swap (m n : Nat) (f : Fin m → Fin n → Amp) :
    sum m (fun i => sum n (f i)) = sum n (fun j => sum m (fun i => f i j)) := by
  induction m with
  | zero => exact (sum_zero n).symm
  | succ m ih =>
    change (sum n (f 0)).add (sum m (fun i => sum n (f i.succ))) =
      sum n (fun j => (f 0 j).add (sum m (fun i => f i.succ j)))
    rw [ih, sum_add]

theorem sum_point (n : Nat) (i : Fin n) (x : Amp) :
    sum n (fun j => if j = i then x else Amp.zero) = x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · change (if (0 : Fin (n + 1)) = 0 then x else Amp.zero).add
        (sum n (fun j => if j.succ = 0 then x else Amp.zero)) = x
      simp [Fin.succ_ne_zero, sum_zero, add_zero]
    · change (if (0 : Fin (n + 1)) = i.succ then x else Amp.zero).add
        (sum n (fun j => if j.succ = i.succ then x else Amp.zero)) = x
      simp [Ne.symm (Fin.succ_ne_zero i), Fin.succ_inj, ih, zero_add]

abbrev Matrix (n : Nat) := Fin n → Fin n → Amp
abbrev Vector (n : Nat) := Fin n → Amp

def adjoint {n : Nat} (m : Matrix n) : Matrix n := fun i j => (m j i).conj

def multiply {n : Nat} (a b : Matrix n) : Matrix n :=
  fun i j => sum n (fun k => (a i k).mul (b k j))

def applyMatrix {n : Nat} (m : Matrix n) (v : Vector n) : Vector n :=
  fun i => sum n (fun j => (m i j).mul (v j))

def scaledIdentity (n : Nat) (norm : Int) : Matrix n :=
  fun i j => if i = j then real norm else Amp.zero

def scaled {n : Nat} (norm : Int) (v : Vector n) : Vector n := fun i => scale norm (v i)

def normalized {n : Nat} (norm : Int) (v : Vector n) : Vector n := fun i => (v i).over norm

theorem adjoint_adjoint {n : Nat} (m : Matrix n) : adjoint (adjoint m) = m := by
  funext i j
  exact conj_conj (m i j)

theorem apply_composition {n : Nat} (a b : Matrix n) (v : Vector n) :
    applyMatrix a (applyMatrix b v) = applyMatrix (multiply a b) v := by
  funext i
  calc
    applyMatrix a (applyMatrix b v) i =
        sum n (fun j => sum n (fun k => (a i j).mul ((b j k).mul (v k)))) := by
      apply congrArg (sum n)
      funext j
      exact mul_sum n (a i j) (fun k => (b j k).mul (v k))
    _ = sum n (fun k => sum n (fun j => (a i j).mul ((b j k).mul (v k)))) := sum_swap n n _
    _ = applyMatrix (multiply a b) v i := by
      apply congrArg (sum n)
      funext k
      change sum n (fun j => (a i j).mul ((b j k).mul (v k))) =
        (sum n (fun j => (a i j).mul (b j k))).mul (v k)
      simp only [sum_mul, mul_assoc]

theorem apply_scaled_identity {n : Nat} (norm : Int) (v : Vector n) :
    applyMatrix (scaledIdentity n norm) v = scaled norm v := by
  funext i
  calc
    applyMatrix (scaledIdentity n norm) v i =
        sum n (fun j => if j = i then scale norm (v i) else Amp.zero) := by
      apply congrArg (sum n)
      funext j
      by_cases h : j = i
      · subst j
        simp [scaledIdentity, real_mul]
      · simp [scaledIdentity, h, Ne.symm h, zero_mul]
    _ = scaled norm v i := sum_point n i (scale norm (v i))

theorem apply_scale {n : Nat} (m : Matrix n) (norm : Int) (v : Vector n) :
    applyMatrix m (scaled norm v) = scaled norm (applyMatrix m v) := by
  funext i
  change sum n (fun j => (m i j).mul (scale norm (v j))) =
    scale norm (sum n (fun j => (m i j).mul (v j)))
  simp only [← real_mul, mul_sum]
  apply congrArg (sum n)
  funext j
  rw [← mul_assoc, ← mul_assoc, mul_comm (m i j) (real norm)]

theorem normalize_scale {n : Nat} (norm : Int) (v : Vector n) (hn : norm ≠ 0) :
    normalized norm (scaled norm v) = v := by
  funext i
  exact over_scale norm (v i) hn

theorem scaled_roundtrips {n : Nat} (m : Matrix n) (norm : Int)
    (left : multiply (adjoint m) m = scaledIdentity n norm)
    (right : multiply m (adjoint m) = scaledIdentity n norm) (v : Vector n) :
    applyMatrix (adjoint m) (applyMatrix m v) = scaled norm v ∧
      applyMatrix m (applyMatrix (adjoint m) v) = scaled norm v := by
  constructor
  · rw [apply_composition, left, apply_scaled_identity]
  · rw [apply_composition, right, apply_scaled_identity]

theorem exact_roundtrips {n : Nat} (m : Matrix n) (norm : Int) (positive : 0 < norm)
    (left : multiply (adjoint m) m = scaledIdentity n norm)
    (right : multiply m (adjoint m) = scaledIdentity n norm) (v : Vector n) :
    normalized norm (applyMatrix (adjoint m) (applyMatrix m v)) = v ∧
      normalized norm (applyMatrix m (applyMatrix (adjoint m) v)) = v := by
  have h := scaled_roundtrips m norm left right v
  have hn : norm ≠ 0 := Int.ne_of_gt positive
  constructor
  · rw [h.1, normalize_scale norm v hn]
  · rw [h.2, normalize_scale norm v hn]

theorem right_inverse_of_exact_divisibility {n : Nat} (m : Matrix n) (norm : Int) (positive : 0 < norm)
    (right : multiply m (adjoint m) = scaledIdentity n norm) (v : Vector n)
    (integral : ∀ i, divisible norm (applyMatrix (adjoint m) v i)) :
    applyMatrix m (normalized norm (applyMatrix (adjoint m) v)) = v := by
  let candidate := normalized norm (applyMatrix (adjoint m) v)
  have exact_division : scaled norm candidate = applyMatrix (adjoint m) v := by
    funext i
    exact scale_over norm _ (integral i)
  have hn : norm ≠ 0 := Int.ne_of_gt positive
  calc
    applyMatrix m candidate = normalized norm (scaled norm (applyMatrix m candidate)) :=
      (normalize_scale norm (applyMatrix m candidate) hn).symm
    _ = normalized norm (applyMatrix m (scaled norm candidate)) := by rw [apply_scale]
    _ = normalized norm (applyMatrix m (applyMatrix (adjoint m) v)) := by rw [exact_division]
    _ = v := by
      rw [apply_composition, right, apply_scaled_identity, normalize_scale norm v hn]

theorem apply_add {n : Nat} (m : Matrix n) (x y : Vector n) :
    applyMatrix m (fun i => (x i).add (y i)) =
      fun i => (applyMatrix m x i).add (applyMatrix m y i) := by
  funext i
  simp only [applyMatrix, mul_add, sum_add]

theorem apply_scalar {n : Nat} (m : Matrix n) (a : Amp) (x : Vector n) :
    applyMatrix m (fun i => a.mul (x i)) =
      fun i => a.mul (applyMatrix m x i) := by
  funext i
  rw [applyMatrix, applyMatrix, mul_sum]
  apply congrArg (sum n)
  funext j
  rw [← mul_assoc, ← mul_assoc, mul_comm (m i j) a]

private theorem conj_add (x y : Amp) : (x.add y).conj = x.conj.add y.conj := by
  cases x
  cases y
  simp [Amp.add, Amp.conj, Int.neg_add]

private theorem conj_mul (x y : Amp) : (x.mul y).conj = x.conj.mul y.conj := by
  cases x
  cases y
  simp only [Amp.conj, Amp.mul, Amp.mk.injEq]
  grind

private theorem conj_sum (n : Nat) (f : Fin n → Amp) :
    (sum n f).conj = sum n (fun i => (f i).conj) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((f 0).add (sum n (fun i => f i.succ))).conj =
      (f 0).conj.add (sum n (fun i => (f i.succ).conj))
    rw [conj_add, ih]

def inner {n : Nat} (x y : Vector n) : Amp :=
  sum n (fun i => (x i).conj.mul (y i))

theorem inner_adjoint {n : Nat} (m : Matrix n) (x y : Vector n) :
    inner (applyMatrix m x) y = inner x (applyMatrix (adjoint m) y) := by
  calc
    inner (applyMatrix m x) y =
        sum n (fun i => sum n (fun j => ((m i j).conj.mul (x j).conj).mul (y i))) := by
      apply congrArg (sum n)
      funext i
      simp only [applyMatrix, conj_sum, conj_mul, sum_mul]
    _ = sum n (fun j => sum n (fun i => ((m i j).conj.mul (x j).conj).mul (y i))) :=
      sum_swap n n _
    _ = inner x (applyMatrix (adjoint m) y) := by
      apply congrArg (sum n)
      funext j
      simp only [applyMatrix, adjoint, mul_sum]
      apply congrArg (sum n)
      funext i
      rw [← mul_assoc, mul_comm (x j).conj (m i j).conj]

theorem inner_scaled {n : Nat} (norm : Int) (x y : Vector n) :
    inner x (scaled norm y) = scale norm (inner x y) := by
  simp only [scaled, ← real_mul, inner, mul_sum]
  apply congrArg (sum n)
  funext i
  rw [← mul_assoc, ← mul_assoc, mul_comm (x i).conj (real norm)]

theorem checked_inner {n : Nat} (m : Matrix n) (norm : Int)
    (left : multiply (adjoint m) m = scaledIdentity n norm)
    (x y : Vector n) : inner (applyMatrix m x) (applyMatrix m y) = scale norm (inner x y) := by
  rw [inner_adjoint, apply_composition, left, apply_scaled_identity, inner_scaled]

#print axioms apply_add
#print axioms apply_scalar
#print axioms inner_adjoint
#print axioms checked_inner

private theorem lookup_adjoint (table : List ((Nat × Nat) × Amp)) (r c : Nat) :
    (table.map (fun ((i, j), a) => ((j, i), a.conj))).lookup (r, c) =
      (table.lookup (c, r)).map Amp.conj := by
  induction table with
  | nil => rfl
  | cons row tail ih =>
    rcases row with ⟨⟨i, j⟩, a⟩
    simp only [List.map_cons, List.lookup_cons]
    have same : ((r, c) == (j, i)) = ((c, r) == (i, j)) := by
      change ((r == j) && (c == i)) = ((c == i) && (r == j))
      exact Bool.and_comm _ _
    rw [same]
    cases ((c, r) == (i, j)) with
    | false => exact ih
    | true => rfl

theorem entry_adjoint (gate : Gate) (r c : Nat) :
    gate.adjoint.entry r c = (gate.entry c r).conj := by
  unfold Gate.entry Gate.adjoint
  rw [lookup_adjoint]
  cases gate.table.lookup (c, r) <;> rfl

def matrixOf (gate : Gate) : Matrix (2 ^ gate.arity) :=
  fun i j => gate.entry i.val j.val

theorem matrixOf_adjoint (gate : Gate) :
    matrixOf gate.adjoint = adjoint (matrixOf gate) := by
  funext i j
  exact entry_adjoint gate i.val j.val

theorem checked_gate_scaled_roundtrips (gate : Gate)
    (left : multiply (matrixOf gate.adjoint) (matrixOf gate) = scaledIdentity (2 ^ gate.arity) gate.norm)
    (right : multiply (matrixOf gate) (matrixOf gate.adjoint) = scaledIdentity (2 ^ gate.arity) gate.norm)
    (v : Vector (2 ^ gate.arity)) :
    applyMatrix (matrixOf gate.adjoint) (applyMatrix (matrixOf gate) v) = scaled gate.norm v ∧
      applyMatrix (matrixOf gate) (applyMatrix (matrixOf gate.adjoint) v) = scaled gate.norm v := by
  rw [matrixOf_adjoint] at left right ⊢
  exact scaled_roundtrips (matrixOf gate) gate.norm left right v

theorem checked_gate_exact_roundtrips (gate : Gate) (positive : 0 < gate.norm)
    (left : multiply (matrixOf gate.adjoint) (matrixOf gate) = scaledIdentity (2 ^ gate.arity) gate.norm)
    (right : multiply (matrixOf gate) (matrixOf gate.adjoint) = scaledIdentity (2 ^ gate.arity) gate.norm)
    (v : Vector (2 ^ gate.arity)) :
    normalized gate.norm (applyMatrix (matrixOf gate.adjoint) (applyMatrix (matrixOf gate) v)) = v ∧
      normalized gate.norm (applyMatrix (matrixOf gate) (applyMatrix (matrixOf gate.adjoint) v)) = v := by
  rw [matrixOf_adjoint] at left right ⊢
  exact exact_roundtrips (matrixOf gate) gate.norm positive left right v

private def rotationGate : Gate := (run {} unitary.dropLast).gate 0

theorem rotationGate_certificate :
    multiply (matrixOf rotationGate.adjoint) (matrixOf rotationGate) =
      scaledIdentity (2 ^ rotationGate.arity) rotationGate.norm ∧
    multiply (matrixOf rotationGate) (matrixOf rotationGate.adjoint) =
      scaledIdentity (2 ^ rotationGate.arity) rotationGate.norm := by
  have entries : ∀ i j : Fin 2,
      multiply (matrixOf rotationGate.adjoint) (matrixOf rotationGate) i j =
        scaledIdentity 2 rotationGate.norm i j ∧
      multiply (matrixOf rotationGate) (matrixOf rotationGate.adjoint) i j =
        scaledIdentity 2 rotationGate.norm i j := by
    intro i j
    have choices (index : Fin 2) : index = 0 ∨ index = 1 := by
      have bound := index.isLt
      have value : index.val = 0 ∨ index.val = 1 := by omega
      exact value.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
    rcases choices i with rfl | rfl <;> rcases choices j with rfl | rfl <;> decide
  exact ⟨funext fun i => funext fun j => (entries i j).1,
    funext fun i => funext fun j => (entries i j).2⟩

#print axioms rotationGate_certificate
#print axioms adjoint_adjoint
#print axioms scaled_roundtrips
#print axioms exact_roundtrips
#print axioms right_inverse_of_exact_divisibility
#print axioms matrixOf_adjoint
#print axioms checked_gate_scaled_roundtrips
#print axioms checked_gate_exact_roundtrips

end Glean.Quantum.MatrixRoundtrip
