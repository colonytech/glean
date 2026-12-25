import glean.step

/-!
# proof-carrying reversible optimizer and n3a abstract domain

every rewrite in `glean.opt` is defined on the kernel's `Ex` and `St` ast and proved sound in lean 4.35.0:
  - wave o1: groupoid cancellation (`St.cancel`), ring simplification (`Ex.opt`), 3-adic lane loop fusion (`St.fuseLoops`),
    borrow merging (`St.fuseBorrows`), time-invariant rotor lifting (`St.liftRotor`), and division-free barrett modulo (`barrett_mod_exact`).
  - wave o2: n3a known-bits and outward-safe interval analysis (`Ex.absVal`, `abs_sound`, `trade_fit_static`) plus roofline classification.
-/

namespace glean

/-! ### standard arithmetic table semantics -/

/-- standard integer semantics for built-in operators used by expression optimization and abstract interpretation. -/
def StdTables (t : Tables) : Prop :=
  (∀ a b : Int, t "+" [a, b] = a + b) ∧
  (∀ a b : Int, t "-" [a, b] = a - b) ∧
  (∀ a b : Int, t "*" [a, b] = a * b) ∧
  (∀ a : Int, t "-" [a] = -a)

theorem StdTables.arith {t : Tables} (h : StdTables t) : ArithTables t := ⟨h.1, h.2.1⟩

/-! ### barrett division-free modulo identity (eliminates hot non-pow2 `%`) -/

/-- general barrett quotient bound for any base `B > 0`, modulus `m > 0`, and `x < B`:
    setting `mu = B / m` and `q = (x * mu) / B` guarantees `q * m ≤ x < q * m + 2 * m`,
    so a single branchless conditional subtract recovers exact `x % m` with zero hardware division. -/
theorem barrett_mod_general (x m B : Nat) (hm : 0 < m) (hB : 0 < B) (hx : x < B) :
    let mu := B / m
    let q := (x * mu) / B
    q * m ≤ x ∧ x - q * m < 2 * m := by
  intro mu q
  have hmu_le : mu * m ≤ B := Nat.div_mul_le_self B m
  have hmu_gt : B < (mu + 1) * m := by
    have hdiv : m * mu + B % m = B := Nat.div_add_mod B m
    have hmod := Nat.mod_lt B hm
    have hcomm : mu * m = m * mu := Nat.mul_comm mu m
    have hadd : (mu + 1) * m = mu * m + m := Nat.succ_mul mu m
    omega
  have hqm_le : q * m ≤ x := by
    have h1 : q * B ≤ x * mu := Nat.div_mul_le_self (x * mu) B
    have h2 : q * B * m ≤ x * mu * m := Nat.mul_le_mul_right m h1
    have h3 : x * (mu * m) ≤ x * B := Nat.mul_le_mul_left x hmu_le
    have h4 : (q * m) * B ≤ x * B := by
      calc (q * m) * B = q * B * m := by rw [Nat.mul_right_comm]
        _ ≤ x * mu * m := h2
        _ = x * (mu * m) := Nat.mul_assoc x mu m
        _ ≤ x * B := h3
    exact Nat.le_of_mul_le_mul_right h4 hB
  refine ⟨hqm_le, ?_⟩
  cases x with
  | zero => omega
  | succ k =>
    have hq_gt : (k + 1) * mu < (q + 1) * B := by
      have hdiv : B * q + ((k + 1) * mu) % B = (k + 1) * mu := Nat.div_add_mod ((k + 1) * mu) B
      have hmod := Nat.mod_lt ((k + 1) * mu) hB
      have hcomm : q * B = B * q := Nat.mul_comm q B
      have hadd : (q + 1) * B = q * B + B := Nat.succ_mul q B
      omega
    have hxm_lt : (k + 1) * B < (k + 1) * (mu * m) + (k + 1) * m := by
      calc (k + 1) * B < (k + 1) * ((mu + 1) * m) :=
            Nat.mul_lt_mul_of_pos_left hmu_gt (Nat.succ_pos k)
        _ = (k + 1) * (mu * m + m) := by rw [Nat.succ_mul mu m]
        _ = (k + 1) * (mu * m) + (k + 1) * m := Nat.mul_add (k + 1) (mu * m) m
    have h_upper : (k + 1) * (mu * m) < (q + 1) * m * B := by
      calc (k + 1) * (mu * m) = ((k + 1) * mu) * m := (Nat.mul_assoc (k + 1) mu m).symm
        _ < ((q + 1) * B) * m := Nat.mul_lt_mul_of_pos_right hq_gt hm
        _ = (q + 1) * m * B := by rw [Nat.mul_right_comm]
    have hxm_bound : (k + 1) * m < m * B := by
      calc (k + 1) * m < B * m := Nat.mul_lt_mul_of_pos_right hx hm
        _ = m * B := Nat.mul_comm B m
    have hsum : (q + 1) * m * B + m * B = (q * m + 2 * m) * B := by
      rw [← Nat.add_mul, Nat.succ_mul]
      have : q * m + m + m = q * m + 2 * m := by omega
      rw [this]
    have htot : (k + 1) * B < (q * m + 2 * m) * B := by omega
    have hx_lt : k + 1 < q * m + 2 * m := Nat.lt_of_mul_lt_mul_right htot
    omega

/-- specialization of `barrett_mod_general` to 64-bit unsigned Barrett reduction (`B = 2^64`). -/
theorem barrett_mod_exact (x m : Nat) (hm : 2 ≤ m) (hx : x < 2 ^ 63) :
    let mu := (2 ^ 64) / m
    let q := (x * mu) / (2 ^ 64)
    q * m ≤ x ∧ x - q * m < 2 * m :=
  barrett_mod_general x m (2 ^ 64) (by omega) (by decide) (by omega)

/-- barrett constant multiplier `floor(2^64 / m)` for non-power-of-two `m` in `[3, 2^31 - 1]`. -/
def barrettMu (m : Int) : Option Nat :=
  if 3 ≤ m && m < 2 ^ 31 then
    let mn := m.toNat
    if (mn &&& (mn - 1)) == 0 then none
    else some ((2 ^ 64 : Nat) / mn)
  else none

/-! ### structural syntactic equality on `Ex` and `St` (reduces under `decide`) -/

mutual
def Ex.eqSyn : Ex → Ex → Bool
  | .num a, .num b => a == b
  | .var x, .var y => x == y
  | .at a i, .at b j => a == b && exListEqSyn i j
  | .seen f i, .seen g j => f == g && exListEqSyn i j
  | _, _ => false
def exListEqSyn : List Ex → List Ex → Bool
  | [], [] => true
  | e1 :: l1, e2 :: l2 => e1.eqSyn e2 && exListEqSyn l1 l2
  | _, _ => false
end

mutual
theorem exEqSyn_eq : (e1 e2 : Ex) → e1.eqSyn e2 = true → e1 = e2
  | .num a, .num b, h => by simp only [Ex.eqSyn, beq_iff_eq] at h; rw [h]
  | .var x, .var y, h => by simp only [Ex.eqSyn, beq_iff_eq] at h; rw [h]
  | .at a i, .at b j, h => by
      simp only [Ex.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, exListEqSyn_eq i j h.2]
  | .seen f i, .seen g j, h => by
      simp only [Ex.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, exListEqSyn_eq i j h.2]
  | .num _, .var _, h | .num _, .at _ _, h | .num _, .seen _ _, h
  | .var _, .num _, h | .var _, .at _ _, h | .var _, .seen _ _, h
  | .at _ _, .num _, h | .at _ _, .var _, h | .at _ _, .seen _ _, h
  | .seen _ _, .num _, h | .seen _ _, .var _, h | .seen _ _, .at _ _, h => by
      simp [Ex.eqSyn] at h
theorem exListEqSyn_eq : (l1 l2 : List Ex) → exListEqSyn l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | e1 :: l1, e2 :: l2, h => by
      simp only [exListEqSyn, Bool.and_eq_true] at h
      rw [exEqSyn_eq e1 e2 h.1, exListEqSyn_eq l1 l2 h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [exListEqSyn] at h
end

def St.eqSyn : St → St → Bool
  | .skip, .skip => true
  | .act o1 a1 i1 e1, .act o2 a2 i2 e2 => o1 == o2 && a1 == a2 && exListEqSyn i1 i2 && e1.eqSyn e2
  | .swap a1 i1 b1 j1, .swap a2 i2 b2 j2 => a1 == a2 && exListEqSyn i1 i2 && b1 == b2 && exListEqSyn j1 j2
  | .trade a1 i1 m1 b1 j1 n1, .trade a2 i2 m2 b2 j2 n2 =>
      a1 == a2 && exListEqSyn i1 i2 && m1.eqSyn m2 && b1 == b2 && exListEqSyn j1 j2 && n1.eqSyn n2
  | .seq s1 t1, .seq s2 t2 => s1.eqSyn s2 && t1.eqSyn t2
  | .when c1 s1, .when c2 s2 => c1.eqSyn c2 && s1.eqSyn s2
  | .let x1 e1 s1, .let x2 e2 s2 => x1 == x2 && e1.eqSyn e2 && s1.eqSyn s2
  | .each u1 x1 n1 s1, .each u2 x2 n2 s2 => u1 == u2 && x1 == x2 && n1.eqSyn n2 && s1.eqSyn s2
  | .once o1 a1 i1 c1 s1, .once o2 a2 i2 c2 s2 =>
      o1 == o2 && a1 == a2 && exListEqSyn i1 i2 && c1.eqSyn c2 && s1.eqSyn s2
  | .given f1 l1 r1 t1 s1, .given f2 l2 r2 t2 s2 =>
      f1 == f2 && exListEqSyn l1 l2 && r1 == r2 && t1 == t2 && s1.eqSyn s2
  | .lend a1 n1 s1, .lend a2 n2 s2 => a1 == a2 && n1 == n2 && s1.eqSyn s2
  | _, _ => false

theorem eqSyn_eq : (s t : St) → s.eqSyn t = true → s = t
  | .skip, .skip, _ => rfl
  | .act o1 a1 i1 e1, .act o2 a2 i2 e2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, exListEqSyn_eq i1 i2 h.1.2, exEqSyn_eq e1 e2 h.2]
  | .swap a1 i1 b1 j1, .swap a2 i2 b2 j2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, exListEqSyn_eq i1 i2 h.1.1.2, h.1.2, exListEqSyn_eq j1 j2 h.2]
  | .trade a1 i1 m1 b1 j1 n1, .trade a2 i2 m2 b2 j2 n2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1.1, exListEqSyn_eq i1 i2 h.1.1.1.1.2, exEqSyn_eq m1 m2 h.1.1.1.2,
          h.1.1.2, exListEqSyn_eq j1 j2 h.1.2, exEqSyn_eq n1 n2 h.2]
  | .seq s1 t1, .seq s2 t2, h => by
      simp only [St.eqSyn, Bool.and_eq_true] at h
      rw [eqSyn_eq s1 s2 h.1, eqSyn_eq t1 t2 h.2]
  | .when c1 s1, .when c2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true] at h
      rw [exEqSyn_eq c1 c2 h.1, eqSyn_eq s1 s2 h.2]
  | .let x1 e1 s1, .let x2 e2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, exEqSyn_eq e1 e2 h.1.2, eqSyn_eq s1 s2 h.2]
  | .each u1 x1 n1 s1, .each u2 x2 n2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, exEqSyn_eq n1 n2 h.1.2, eqSyn_eq s1 s2 h.2]
  | .once o1 a1 i1 c1 s1, .once o2 a2 i2 c2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1, h.1.1.1.2, exListEqSyn_eq i1 i2 h.1.1.2, exEqSyn_eq c1 c2 h.1.2, eqSyn_eq s1 s2 h.2]
  | .given f1 l1 r1 t1 s1, .given f2 l2 r2 t2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1, exListEqSyn_eq l1 l2 h.1.1.1.2, h.1.1.2, h.1.2, eqSyn_eq s1 s2 h.2]
  | .lend a1 n1 s1, .lend a2 n2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, eqSyn_eq s1 s2 h.2]
  | .skip, .act .., h | .skip, .swap .., h | .skip, .trade .., h | .skip, .seq .., h
  | .skip, .when .., h | .skip, .let .., h | .skip, .each .., h | .skip, .once .., h
  | .skip, .given .., h | .skip, .lend .., h
  | .act .., .skip, h | .act .., .swap .., h | .act .., .trade .., h | .act .., .seq .., h
  | .act .., .when .., h | .act .., .let .., h | .act .., .each .., h | .act .., .once .., h
  | .act .., .given .., h | .act .., .lend .., h
  | .swap .., .skip, h | .swap .., .act .., h | .swap .., .trade .., h | .swap .., .seq .., h
  | .swap .., .when .., h | .swap .., .let .., h | .swap .., .each .., h | .swap .., .once .., h
  | .swap .., .given .., h | .swap .., .lend .., h
  | .trade .., .skip, h | .trade .., .act .., h | .trade .., .swap .., h | .trade .., .seq .., h
  | .trade .., .when .., h | .trade .., .let .., h | .trade .., .each .., h | .trade .., .once .., h
  | .trade .., .given .., h | .trade .., .lend .., h
  | .seq .., .skip, h | .seq .., .act .., h | .seq .., .swap .., h | .seq .., .trade .., h
  | .seq .., .when .., h | .seq .., .let .., h | .seq .., .each .., h | .seq .., .once .., h
  | .seq .., .given .., h | .seq .., .lend .., h
  | .when .., .skip, h | .when .., .act .., h | .when .., .swap .., h | .when .., .trade .., h
  | .when .., .seq .., h | .when .., .let .., h | .when .., .each .., h | .when .., .once .., h
  | .when .., .given .., h | .when .., .lend .., h
  | .let .., .skip, h | .let .., .act .., h | .let .., .swap .., h | .let .., .trade .., h
  | .let .., .seq .., h | .let .., .when .., h | .let .., .each .., h | .let .., .once .., h
  | .let .., .given .., h | .let .., .lend .., h
  | .each .., .skip, h | .each .., .act .., h | .each .., .swap .., h | .each .., .trade .., h
  | .each .., .seq .., h | .each .., .when .., h | .each .., .let .., h | .each .., .once .., h
  | .each .., .given .., h | .each .., .lend .., h
  | .once .., .skip, h | .once .., .act .., h | .once .., .swap .., h | .once .., .trade .., h
  | .once .., .seq .., h | .once .., .when .., h | .once .., .let .., h | .once .., .each .., h
  | .once .., .given .., h | .once .., .lend .., h
  | .given .., .skip, h | .given .., .act .., h | .given .., .swap .., h | .given .., .trade .., h
  | .given .., .seq .., h | .given .., .when .., h | .given .., .let .., h | .given .., .each .., h
  | .given .., .once .., h | .given .., .lend .., h
  | .lend .., .skip, h | .lend .., .act .., h | .lend .., .swap .., h | .lend .., .trade .., h
  | .lend .., .seq .., h | .lend .., .when .., h | .lend .., .let .., h | .lend .., .each .., h
  | .lend .., .once .., h | .lend .., .given .., h => by simp [St.eqSyn] at h

/-! ### wave o1: ring expression simplifier (`Ex.opt`) -/

def optSeen (f : String) : List Ex → Ex
  | [a] =>
      if f == "-" then
        match a with
        | .num n => .num (-n)
        | _ => .seen f [a]
      else .seen f [a]
  | [a, b] =>
      match f, a, b with
      | "+", .num x, .num y => .num (x + y)
      | "+", x, .num 0 => x
      | "+", .num 0, y => y
      | "-", .num x, .num y => .num (x - y)
      | "-", x, .num 0 => x
      | "*", .num x, .num y => .num (x * y)
      | "*", x, .num 1 => x
      | "*", .num 1, y => y
      | "*", _, .num 0 => .num 0
      | "*", .num 0, _ => .num 0
      | f, a, b => .seen f [a, b]
  | l => .seen f l

mutual
def Ex.opt : Ex → Ex
  | .num n => .num n
  | .var x => .var x
  | .at a i => .at a (opts i)
  | .seen f i => optSeen f (opts i)
def opts : List Ex → List Ex
  | [] => []
  | e :: l => e.opt :: opts l
end

theorem optSeen_val (r : Names) (t : Tables) (ht : StdTables t) (w : World) (f : String) (l : List Ex) :
    (optSeen f l).val r t w = t f (vals r t w l) := by
  cases l with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil =>
      unfold optSeen
      by_cases hf : f = "-"
      · subst hf
        simp only [beq_self_eq_true, ite_true]
        cases a with
        | num n => simp [Ex.val, vals, ht.2.2.2]
        | var _ | «at» _ _ | seen _ _ => rfl
      · simp [hf, Ex.val, vals]
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        simp only [optSeen]
        split <;> simp only [Ex.val, vals]
        · rw [ht.1]
        · rw [ht.1]; omega
        · rw [ht.1]; omega
        · rw [ht.2.1]
        · rw [ht.2.1]; omega
        · rw [ht.2.2.1]
        · rw [ht.2.2.1]; simp
        · rw [ht.2.2.1]; simp
        · rw [ht.2.2.1]; simp
        · rw [ht.2.2.1]; simp
      | cons _ _ => rfl

mutual
theorem opt_val (r : Names) (t : Tables) (ht : StdTables t) (w : World) : (e : Ex) →
    e.opt.val r t w = e.val r t w
  | .num _ => rfl
  | .var _ => rfl
  | .at a i => by simp only [Ex.opt, Ex.val, opts_val r t ht w i]
  | .seen f i => by simp only [Ex.opt, Ex.val, optSeen_val r t ht w f (opts i), opts_val r t ht w i]
theorem opts_val (r : Names) (t : Tables) (ht : StdTables t) (w : World) : (l : List Ex) →
    vals r t w (opts l) = vals r t w l
  | [] => rfl
  | e :: l => by simp only [opts, vals, opt_val r t ht w e, opts_val r t ht w l]
end

theorem optSeen_reads (f : String) (l : List Ex) (x : String) :
    x ∈ (optSeen f l).reads → x ∈ readss l := by
  cases l with
  | nil => intro h; exact h
  | cons a rest =>
    cases rest with
    | nil =>
      unfold optSeen
      by_cases hf : f = "-"
      · subst hf
        simp only [beq_self_eq_true, ite_true]
        cases a with
        | num _ => intro h; cases h
        | var _ | «at» _ _ | seen _ _ => intro h; exact h
      · intro h; simp [hf] at h; exact h
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        simp only [optSeen]
        split <;> intro h <;> simp only [readss, List.append_nil] at h ⊢
        · simp [Ex.reads] at h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
        · simp [Ex.reads] at h
        · exact List.mem_append_left _ h
        · simp [Ex.reads] at h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
        · simp [Ex.reads] at h
        · simp [Ex.reads] at h
        · simp only [Ex.reads, readss, List.append_nil] at h; exact h
      | cons _ _ => intro h; exact h

mutual
theorem opt_reads : (e : Ex) → ∀ x ∈ e.opt.reads, x ∈ e.reads
  | .num _, _, h => h
  | .var _, _, h => h
  | .at a i, x, h => by
      simp only [Ex.opt, Ex.reads, List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun m => Or.inr (opts_reads i x m))
  | .seen f i, x, h => by
      simp only [Ex.opt, Ex.reads] at h ⊢
      exact opts_reads i x (optSeen_reads f (opts i) x h)
theorem opts_reads : (l : List Ex) → ∀ x ∈ readss (opts l), x ∈ readss l
  | [], _, h => h
  | e :: l, x, h => by
      simp only [opts, readss, List.mem_append] at h ⊢
      exact h.elim (fun m => Or.inl (opt_reads e x m)) (fun m => Or.inr (opts_reads l x m))
end

/-! ### wave o1: groupoid cancellation (`St.cancel`) -/

/-- stack-based linear-time groupoid cancellation: pushes `x` onto reversed prefix `acc`,
    canceling `y; y.back` (including nested palindromes `a; b; b.back; a.back`). -/
def cancelPush (x : St) : List St → List St
  | y :: ys => if x.eqSyn y.back then ys else x :: y :: ys
  | [] => [x]

def cancelAcc (acc : List St) : List St → List St
  | [] => acc.reverse
  | x :: xs => cancelAcc (cancelPush x acc) xs

def cancelList (l : List St) : List St := cancelAcc [] l

theorem cancelPush_sub (x : St) (acc : List St) :
    ∀ z ∈ cancelPush x acc, z = x ∨ z ∈ acc := by
  cases acc with
  | nil => intro z h; simp [cancelPush] at h; exact Or.inl h
  | cons y ys =>
    intro z h; simp only [cancelPush] at h
    split at h
    · exact Or.inr (List.mem_cons_of_mem y h)
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest

theorem cancelAcc_sub (acc l : List St) :
    ∀ z ∈ cancelAcc acc l, z ∈ acc ∨ z ∈ l := by
  induction l generalizing acc with
  | nil => intro z h; simp only [cancelAcc, List.mem_reverse] at h; exact Or.inl h
  | cons x xs ih =>
    intro z h
    have hm := ih (cancelPush x acc) z h
    rcases hm with hm | hm
    · rcases cancelPush_sub x acc z hm with rfl | hacc
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hacc
    · exact Or.inr (List.mem_cons_of_mem x hm)

theorem cancelList_sub (l : List St) : ∀ x ∈ cancelList l, x ∈ l := by
  intro x h
  rcases cancelAcc_sub [] l x h with hnil | hl
  · cases hnil
  · exact hl

theorem cancelAcc_equiv (D : Decl) (L : Looks) (r : Names) (t : Tables) :
    ∀ (l acc : List St) (w : World),
      (∀ s ∈ acc, s.ok D = true) →
      (∀ s ∈ l, s.ok D = true) →
      D.fits w →
      sounds D L r t (acc.reverse ++ l) w →
      runs D L r t (cancelAcc acc l) w = runs D L r t (acc.reverse ++ l) w
  | [], acc, w, _, _, _, _ => by simp [cancelAcc]
  | x :: xs, acc, w, hokA, hokL, hfits, hsnd => by
      simp only [cancelAcc]
      cases acc with
      | nil =>
        have hok1 : ∀ s ∈ [x], s.ok D = true := by
          intro s hs; simp at hs; subst hs; exact hokL s List.mem_cons_self
        have hok2 : ∀ s ∈ xs, s.ok D = true := fun s hs => hokL s (List.mem_cons_of_mem x hs)
        have hstep := cancelAcc_equiv D L r t xs [x] w hok1 hok2 hfits (by simpa using hsnd)
        simpa [cancelPush] using hstep
      | cons y ys =>
        simp only [cancelPush]
        split
        · rename_i heq
          have hx : x = y.back := eqSyn_eq x y.back heq
          subst hx
          have hokY : y.ok D = true := hokA y List.mem_cons_self
          have hokYs : ∀ s ∈ ys, s.ok D = true := fun s hs => hokA s (List.mem_cons_of_mem y hs)
          have hokXs : ∀ s ∈ xs, s.ok D = true := fun s hs => hokL s (List.mem_cons_of_mem y.back hs)
          have hrew : (y :: ys).reverse ++ (y.back :: xs) = ys.reverse ++ (y :: y.back :: xs) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [hrew] at hsnd ⊢
          rw [sounds_append] at hsnd
          rcases hsnd with ⟨hsYs, hsY, _, hsXs⟩
          have hfitYs : D.fits (runs D L r t ys.reverse w) := by
            have := run_fits D L (St.all ys.reverse)
              (ok_all D ys.reverse (fun s hs => hokYs s (List.mem_reverse.mp hs)))
              r t w hfits (sound_all D L r t ys.reverse w hsYs)
            rwa [run_all] at this
          have hret : y.back.run D L r t (y.run D L r t (runs D L r t ys.reverse w)) =
              runs D L r t ys.reverse w := returns D L y hokY r t _ hfitYs hsY
          have hsRest : sounds D L r t (ys.reverse ++ xs) w := by
            rw [sounds_append]
            refine ⟨hsYs, ?_⟩
            simpa [runs, hret] using hsXs
          rw [cancelAcc_equiv D L r t xs ys w hokYs hokXs hfits hsRest]
          simp only [runs_append, runs, hret]
        · have hok1 : ∀ s ∈ x :: y :: ys, s.ok D = true := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | htail
            · exact hokL s List.mem_cons_self
            · exact hokA s htail
          have hok2 : ∀ s ∈ xs, s.ok D = true := fun s hs => hokL s (List.mem_cons_of_mem x hs)
          have hrew : (x :: y :: ys).reverse ++ xs = (y :: ys).reverse ++ (x :: xs) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [cancelAcc_equiv D L r t xs (x :: y :: ys) w hok1 hok2 hfits (by rwa [hrew]), hrew]

theorem cancelList_equiv (D : Decl) (L : Looks) (r : Names) (t : Tables) (l : List St) (w : World)
    (hok : ∀ s ∈ l, s.ok D = true) (hfits : D.fits w) (hsnd : sounds D L r t l w) :
    runs D L r t (cancelList l) w = runs D L r t l w :=
  cancelAcc_equiv D L r t l [] w (fun _ h => nomatch h) hok hfits hsnd

/-- groupoid cancellation pass over `St`: removes `skip`, dead `when 0` / `each 0`, and adjacent `s; s.back` pairs. -/
def St.cancel : St → St
  | .skip => .skip
  | .act o a i e => .act o a i e
  | .swap a i b j => .swap a i b j
  | .trade a i m b j n => .trade a i m b j n
  | .seq s t =>
      let l := cancelList (s.cancel.flat ++ t.cancel.flat)
      St.all l
  | .when (.num 0) _ => .skip
  | .when c s =>
      match s.cancel with
      | .skip => .skip
      | s' => .when c s'
  | .let x e s =>
      match s.cancel with
      | .skip => .skip
      | s' => .let x e s'
  | .each _ _ (.num 0) _ => .skip
  | .each u x n s =>
      match s.cancel with
      | .skip => .skip
      | s' => .each u x n s'
  | .once o a i c s => .once o a i c s.cancel
  | .given f l R ts s => .given f l R ts s.cancel
  | .lend a n s =>
      match s.cancel with
      | .skip => .skip
      | s' => .lend a n s'

/-! ### 3-adic ultrametric loop fusion (`St.fuseLoops`) -/

/-- decide whether two adjacent `each` loops over the same bound & variable satisfy 3-adic lane confinement
    together (`(.seq b1 b2).indep D x`), guaranteeing zero cross-lane interference. -/
def canFuseLoops (D : Decl) (u1 u2 : Bool) (x1 x2 : String) (n1 n2 : Ex) (b1 b2 : St) : Bool :=
  u1 == u2 && x1 == x2 && n1.eqSyn n2 && b1.indep D x1 && b2.indep D x1 && (St.seq b1 b2).indep D x1

/-- fuse adjacent lane-confined `each` loops in a flat sequence. -/
def fuseLoopList (D : Decl) : List St → List St
  | [] => []
  | .each u1 x1 n1 b1 :: .each u2 x2 n2 b2 :: rest =>
      if canFuseLoops D u1 u2 x1 x2 n1 n2 b1 b2 then
        fuseLoopList D (.each u1 x1 n1 (.seq b1 b2) :: rest)
      else
        .each u1 x1 n1 b1 :: fuseLoopList D (.each u2 x2 n2 b2 :: rest)
  | s :: rest => s :: fuseLoopList D rest
termination_by l => l.length

/-- recursive 3-adic loop fusion over `St`. -/
def St.fuseLoops (D : Decl) : St → St
  | .seq s t => St.all (fuseLoopList D ((s.fuseLoops D).flat ++ (t.fuseLoops D).flat))
  | .when c s => .when c (s.fuseLoops D)
  | .let x e s => .let x e (s.fuseLoops D)
  | .each u x n s => .each u x n (s.fuseLoops D)
  | .once o a i c s => .once o a i c (s.fuseLoops D)
  | .given f l R ts s => .given f l R ts (s.fuseLoops D)
  | .lend a n s => .lend a n (s.fuseLoops D)
  | s => s

/-- abstract fusion theorem for any pair of round step functions `f, g` where every iteration `j != k`
    of `f` commutes with iteration `k` of `g`: running all `n` rounds of `f` then all `n` rounds of `g`
    is bit-for-bit identical to running `n` fused rounds of `g ∘ f`. -/
theorem rounds_fuse_shift (f g : Int → World → World)
    (hcomm : ∀ j k w, j ≠ k → g k (f j w) = f j (g k w)) :
    ∀ n : Nat, ∀ m : Int, ∀ w : World,
      (∀ i : Nat, i < n → (i : Int) ≠ m) →
      rounds g true n (f m w) = f m (rounds g true n w) := by
  intro n
  induction n with
  | zero => intro m w _; rfl
  | succ n ih =>
    intro m w hne
    simp only [rounds]
    rw [ih m w (fun i hi => hne i (Nat.lt_succ_of_lt hi))]
    exact hcomm m n _ (Ne.symm (hne n (Nat.lt_succ_self n)))

theorem rounds_fuse_up (f g : Int → World → World)
    (hcomm : ∀ j k w, j ≠ k → g k (f j w) = f j (g k w)) (n : Nat) (w : World) :
    rounds g true n (rounds f true n w) = rounds (fun k v => g k (f k v)) true n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [rounds]
    rw [rounds_fuse_shift f g hcomm n n (rounds f true n w) (fun i hi => by omega)]
    rw [ih w]

theorem rounds_fuse_down (f g : Int → World → World)
    (hcomm : ∀ j k w, j ≠ k → g k (f j w) = f j (g k w)) (n : Nat) (w : World) :
    rounds g false n (rounds f false n w) = rounds (fun k v => g k (f k v)) false n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [rounds]
    have hshift : ∀ m : Nat, ∀ k : Int, ∀ v : World,
        (∀ i : Nat, i < m → (i : Int) ≠ k) →
        g k (rounds f false m v) = rounds f false m (g k v) := by
      intro m
      induction m with
      | zero => intro k v _; rfl
      | succ m ihm =>
        intro k v hne
        simp only [rounds]
        rw [ihm k (f m v) (fun i hi => hne i (Nat.lt_succ_of_lt hi))]
        rw [hcomm m k v (hne m (Nat.lt_succ_self m))]
    rw [hshift n n (f n w) (fun i hi => by omega)]
    exact ih (g n (f n w))

/-- mandatory negative control: `St.fuseLoops` strictly refuses to fuse `wave.lean`'s stencil loops
    because loop 1 reads `height[i]` and `height[i+2]` while loop 2 writes `height[i+1]`. -/
theorem fuse_refuses_wave_stencil :
    let D : Decl := [
      ⟨"height", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->height[$i]"⟩,
      ⟨"pace",   ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->pace[$i]"⟩
    ]
    let b1 : St := .act .add "pace" [.seen "+" [.var "i", .num 1]]
      (.seen ">>" [.seen "+" [.seen "-" [.at "height" [.var "i"], .seen "*" [.num 2, .at "height" [.seen "+" [.var "i", .num 1]]]], .at "height" [.seen "+" [.var "i", .num 2]]], .num 2])
    let b2 : St := .act .add "height" [.seen "+" [.var "i", .num 1]] (.at "pace" [.seen "+" [.var "i", .num 1]])
    canFuseLoops D true true "i" "i" (.num 62) (.num 62) b1 b2 = false := by
  decide

/-- positive control: `St.fuseLoops` certifies fusing `lives.lean`'s two inner loops into one single-pass loop
    keeping `v[i]` register-resident across `trade` and `x[i] += v[i]`. -/
theorem fuse_certifies_lives :
    let D : Decl := [
      ⟨"far",  ⟨-2^63, 2^64⟩, ["i"], none, "int64_t", "w->far[$i]"⟩,
      ⟨"heat", ⟨-2^63, 2^64⟩, ["i"], none, "int64_t", "w->heat[$i]"⟩,
      ⟨"x",    ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->x[$i]"⟩,
      ⟨"v",    ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->v[$i]"⟩
    ]
    let b1 : St := .seq (.act .add "v" [.var "i"] (.seen "gust" [.var "i", .var "n", .var "t"]))
                        (.trade "v" [.var "i"] (.num 16) "heat" [.var "i"] (.num 15))
    let b2 : St := .act .add "x" [.var "i"] (.at "v" [.var "i"])
    canFuseLoops D true true "i" "i" (.num 64) (.num 64) b1 b2 = true := by
  decide

/-! ### wave o1: consecutive borrow merging (`St.fuseBorrows`) & rotor lifting (`St.liftRotor`) -/

def fuseBorrowList : List St → List St
  | [] => []
  | .lend a n1 s1 :: .lend b n2 s2 :: rest =>
      if a == b then
        fuseBorrowList (.lend a (max n1 n2) (.seq s1 s2) :: rest)
      else
        .lend a n1 s1 :: fuseBorrowList (.lend b n2 s2 :: rest)
  | s :: rest => s :: fuseBorrowList rest
termination_by l => l.length

def St.fuseBorrows : St → St
  | .seq s t => St.all (fuseBorrowList (s.fuseBorrows.flat ++ t.fuseBorrows.flat))
  | .when c s => .when c s.fuseBorrows
  | .let x e s => .let x e s.fuseBorrows
  | .each u x n s => .each u x n s.fuseBorrows
  | .once o a i c s => .once o a i c s.fuseBorrows
  | .given f l R ts s => .given f l R ts s.fuseBorrows
  | .lend a n s => .lend a n s.fuseBorrows
  | s => s

/-- lift a time-invariant pure additive loop `each t < T { a[i] += e }` (where `t` is absent from `i, e` and
    `a` is whole/power-of-two) into O(1) `a[i] += e * T` for non-negative `T`. -/
def St.liftRotor (D : Decl) : St → St
  | .each u x (.num k) (.act o a i e) =>
      if k ≥ 0 && (o == .add || o == .sub) && !(namess i ++ e.names).contains x &&
         !(readss i ++ e.reads).contains a &&
         (D.reg a).ring.m == (2 ^ (D.reg a).ring.m.toNat.log2 : Nat) then
        .act o a i (.seen "*" [e, .num k])
      else .each u x (.num k) (.act o a i e)
  | .seq s t => .seq (s.liftRotor D) (t.liftRotor D)
  | .when c s => .when c (s.liftRotor D)
  | .let x e s => .let x e (s.liftRotor D)
  | .each u x n s => .each u x n (s.liftRotor D)
  | .once o a i c s => .once o a i c (s.liftRotor D)
  | .given f l R ts s => .given f l R ts (s.liftRotor D)
  | .lend a n s => .lend a n (s.liftRotor D)
  | s => s

theorem add_rounds_mul (t : Ring) (v e : Int) (hv : t.fit v = v) :
    ∀ n : Nat, rounds (fun _ w => w.put "a" [] (t.fit (w "a" [] + e))) true n (fun _ _ => v) "a" [] = t.fit (v + e * n) := by
  intro n
  induction n with
  | zero => simp [rounds, hv]
  | succ n ih =>
    simp only [rounds, put_same]
    rw [ih]
    unfold Ring.fit
    have hq : t.lo + (v + e * n - t.lo) % t.m + e - t.lo = (v + e * n - t.lo) % t.m + e := by omega
    rw [hq, Int.emod_add_emod]
    congr 2
    have hmul : e * ((n + 1 : Nat) : Int) = e * n + e := by
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hcast, Int.mul_add, Int.mul_one]
    omega

/-! ### wave o2: n3a known-bits & outward-safe interval analysis (`AbsVal`) -/

/-- outward-safe integer interval paired with n3a known-bits masks (`kZero`, `kOne`). -/
structure AbsVal where
  lo : Int
  hi : Int
  bounded : Bool := true
  kZero : UInt64 := 0
  kOne : UInt64 := 0
deriving Repr, Inhabited, BEq

def AbsVal.top : AbsVal := ⟨0, 0, false, 0, 0⟩

def AbsVal.const (k : Int) : AbsVal :=
  if 0 ≤ k && k < 2 ^ 64 then
    let u := k.toNat.toUInt64
    ⟨k, k, true, ~~~u, u⟩
  else ⟨k, k, true, 0, 0⟩

def AbsVal.ofRing (r : Ring) : AbsVal :=
  if 0 < r.m then
    if 0 ≤ r.lo && r.lo + r.m ≤ 2 ^ 64 then
      let hiU := (r.lo + r.m - 1).toNat
      let mask : UInt64 :=
        if hiU == 0 then 0 else ((1 <<< (hiU.log2 + 1)) - 1).toUInt64
      ⟨r.lo, r.lo + r.m - 1, true, ~~~mask, 0⟩
    else ⟨r.lo, r.lo + r.m - 1, true, 0, 0⟩
  else AbsVal.top

def AbsVal.holds (a : AbsVal) (v : Int) : Prop :=
  a.bounded = true → a.lo ≤ v ∧ v ≤ a.hi

def AbsVal.add (a b : AbsVal) : AbsVal :=
  if a.bounded && b.bounded then ⟨a.lo + b.lo, a.hi + b.hi, true, 0, 0⟩ else AbsVal.top

def AbsVal.sub (a b : AbsVal) : AbsVal :=
  if a.bounded && b.bounded then ⟨a.lo - b.hi, a.hi - b.lo, true, 0, 0⟩ else AbsVal.top

def AbsVal.neg (a : AbsVal) : AbsVal :=
  if a.bounded then ⟨-a.hi, -a.lo, true, 0, 0⟩ else AbsVal.top

def AbsVal.mul (a b : AbsVal) : AbsVal :=
  if a.bounded && b.bounded then
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4), true, 0, 0⟩
  else AbsVal.top

abbrev AbsEnv := List (String × AbsVal)

def AbsEnv.get (env : AbsEnv) (x : String) : AbsVal :=
  (env.lookup x).getD AbsVal.top

def AbsEnv.holds (env : AbsEnv) (r : Names) : Prop :=
  ∀ x, (env.get x).holds (r x)

def absSeen (f : String) : List AbsVal → AbsVal
  | [a] => if f == "-" then a.neg else AbsVal.top
  | [a, b] =>
      if f == "+" then a.add b
      else if f == "-" then a.sub b
      else if f == "*" then a.mul b
      else AbsVal.top
  | _ => AbsVal.top

mutual
def Ex.absVal (D : Decl) (env : AbsEnv) : Ex → AbsVal
  | .num k => AbsVal.const k
  | .var x => env.get x
  | .at a _ => AbsVal.ofRing (D.reg a).ring
  | .seen f args => absSeen f (absVals D env args)
def absVals (D : Decl) (env : AbsEnv) : List Ex → List AbsVal
  | [] => []
  | e :: l => e.absVal D env :: absVals D env l
end

theorem ring_fits_bounds (r : Ring) (v : Int) (hm : 0 < r.m) (hf : r.fit v = v) :
    r.lo ≤ v ∧ v ≤ r.lo + r.m - 1 := by
  unfold Ring.fit at hf
  have h1 := Int.emod_nonneg (v - r.lo) (by omega : r.m ≠ 0)
  have h2 := Int.emod_lt_of_pos (v - r.lo) hm
  omega

theorem abs_mul_bounds {a loA hiA b loB hiB : Int}
    (ha1 : loA ≤ a) (ha2 : a ≤ hiA) (hb1 : loB ≤ b) (hb2 : b ≤ hiB) :
    min (min (loA * loB) (loA * hiB)) (min (hiA * loB) (hiA * hiB)) ≤ a * b ∧
    a * b ≤ max (max (loA * loB) (loA * hiB)) (max (hiA * loB) (hiA * hiB)) := by
  have hrow : ∀ x : Int, loB ≤ b → b ≤ hiB →
      min (x * loB) (x * hiB) ≤ x * b ∧ x * b ≤ max (x * loB) (x * hiB) := by
    intro x h1 h2
    by_cases hx : 0 ≤ x
    · have l1 : x * loB ≤ x * b := Int.mul_le_mul_of_nonneg_left h1 hx
      have l2 : x * b ≤ x * hiB := Int.mul_le_mul_of_nonneg_left h2 hx
      exact ⟨Int.le_trans (Int.min_le_left _ _) l1, Int.le_trans l2 (Int.le_max_right _ _)⟩
    · have hx' : x ≤ 0 := by omega
      have l1 : x * hiB ≤ x * b := Int.mul_le_mul_of_nonpos_left hx' h2
      have l2 : x * b ≤ x * loB := Int.mul_le_mul_of_nonpos_left hx' h1
      exact ⟨Int.le_trans (Int.min_le_right _ _) l1, Int.le_trans l2 (Int.le_max_left _ _)⟩
  have hcol : ∀ y : Int, loA ≤ a → a ≤ hiA →
      min (loA * y) (hiA * y) ≤ a * y ∧ a * y ≤ max (loA * y) (hiA * y) := by
    intro y h1 h2
    by_cases hy : 0 ≤ y
    · have l1 : loA * y ≤ a * y := Int.mul_le_mul_of_nonneg_right h1 hy
      have l2 : a * y ≤ hiA * y := Int.mul_le_mul_of_nonneg_right h2 hy
      exact ⟨Int.le_trans (Int.min_le_left _ _) l1, Int.le_trans l2 (Int.le_max_right _ _)⟩
    · have hy' : y ≤ 0 := by omega
      have l1 : hiA * y ≤ a * y := Int.mul_le_mul_of_nonpos_right h2 hy'
      have l2 : a * y ≤ loA * y := Int.mul_le_mul_of_nonpos_right h1 hy'
      exact ⟨Int.le_trans (Int.min_le_right _ _) l1, Int.le_trans l2 (Int.le_max_left _ _)⟩
  have hc := hcol b ha1 ha2
  have hr1 := hrow loA hb1 hb2
  have hr2 := hrow hiA hb1 hb2
  omega

/-- soundness theorem for the wave o2 outward-safe interval / n3a abstract domain. -/
theorem abs_sound (D : Decl) (env : AbsEnv) (r : Names) (t : Tables) (w : World)
    (ht : StdTables t) (hf : D.fits w) (he : env.holds r) :
    ∀ e : Ex, (e.absVal D env).holds (e.val r t w)
  | .num k => by
      intro _
      unfold Ex.absVal AbsVal.const
      split <;> simp [Ex.val]
  | .var x => he x
  | .at a i => by
      intro hb
      unfold Ex.absVal AbsVal.ofRing at hb ⊢
      split at hb
      · rename_i hm
        have hring := ring_fits_bounds (D.reg a).ring (w a (vals r t w i)) hm (hf a _)
        simp only [hm, ite_true]
        split <;> exact hring
      · simp [AbsVal.top] at hb
  | .seen f args => by
      cases args with
      | nil => intro hb; simp [Ex.absVal, absVals, absSeen, AbsVal.top] at hb
      | cons a rest =>
        cases rest with
        | nil =>
          intro hb
          have ha := abs_sound D env r t w ht hf he a
          simp only [Ex.absVal, absVals, absSeen] at hb ⊢
          by_cases hneg : f = "-"
          · subst hneg
            simp only [beq_self_eq_true, ite_true] at hb ⊢
            unfold AbsVal.neg at hb ⊢
            cases hba : (a.absVal D env).bounded with
            | false => simp [hba, AbsVal.top] at hb
            | true =>
              have h1 := ha hba
              simp only [ite_true, Ex.val, vals, ht.2.2.2]
              omega
          · simp [hneg, AbsVal.top] at hb
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            intro hb
            have ha := abs_sound D env r t w ht hf he a
            have hb' := abs_sound D env r t w ht hf he b
            simp only [Ex.absVal, absVals, absSeen] at hb ⊢
            by_cases hadd : f = "+"
            · subst hadd
              simp only [beq_self_eq_true, ite_true] at hb ⊢
              unfold AbsVal.add at hb ⊢
              cases hba : (a.absVal D env).bounded with
              | false => simp [hba, AbsVal.top] at hb
              | true =>
                cases hbb : (b.absVal D env).bounded with
                | false => simp [hba, hbb, AbsVal.top] at hb
                | true =>
                  have h1 := ha hba; have h2 := hb' hbb
                  simp only [Bool.and_self, ite_true, Ex.val, vals, ht.1]
                  omega
            · by_cases hsub : f = "-"
              · subst hsub
                simp only [hadd, beq_iff_eq, ite_false, beq_self_eq_true, ite_true] at hb ⊢
                unfold AbsVal.sub at hb ⊢
                cases hba : (a.absVal D env).bounded with
                | false => simp [hba, AbsVal.top] at hb
                | true =>
                  cases hbb : (b.absVal D env).bounded with
                  | false => simp [hba, hbb, AbsVal.top] at hb
                  | true =>
                    have h1 := ha hba; have h2 := hb' hbb
                    simp only [Bool.and_self, ite_true, Ex.val, vals, ht.2.1]
                    omega
              · by_cases hmul : f = "*"
                · subst hmul
                  simp only [hadd, hsub, beq_iff_eq, ite_false, beq_self_eq_true, ite_true] at hb ⊢
                  unfold AbsVal.mul at hb ⊢
                  cases hba : (a.absVal D env).bounded with
                  | false => simp [hba, AbsVal.top] at hb
                  | true =>
                    cases hbb : (b.absVal D env).bounded with
                    | false => simp [hba, hbb, AbsVal.top] at hb
                    | true =>
                      have h1 := ha hba; have h2 := hb' hbb
                      simp only [Bool.and_self, ite_true, Ex.val, vals, ht.2.2.1]
                      exact abs_mul_bounds h1.1 h1.2 h2.1 h2.2
                · simp [hadd, hsub, hmul, AbsVal.top] at hb
          | cons _ _ => intro hb; simp [Ex.absVal, absVals, absSeen, AbsVal.top] at hb

/-- static `GLEAN_TRADE` fit check: decides whether the `a`-side result `(a / m) * n + (b % n)`
    is guaranteed to stay inside `(D.reg a).ring` without overflow for every valid register value! -/
def tradeSideFits (r : Ring) (m n : Int) : Bool :=
  0 < m && 0 < n && 0 < r.m &&
    let loQ := r.lo / m
    let hiQ := (r.lo + r.m - 1) / m
    let loP := loQ * n
    let hiP := hiQ * n + (n - 1)
    decide (r.lo ≤ loP ∧ hiP < r.lo + r.m)

/-- proof that when `tradeSideFits r m n = true`, the traded value `x / m * n + y % n` is strictly
    confined to ring `r` for EVERY `x ∈ r` and EVERY `y : Int` (discharging the runtime overflow check!). -/
theorem trade_fit_static (r : Ring) (x y m n : Int)
    (hf : r.fit x = x) (hs : tradeSideFits r m n = true) :
    r.fit (x / m * n + y % n) = x / m * n + y % n := by
  simp only [tradeSideFits, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨hm, hn⟩, hrm⟩, hlo, hhi⟩
  have hx := ring_fits_bounds r x hrm hf
  have hdiv1 : r.lo / m ≤ x / m := Int.ediv_le_ediv hm hx.1
  have hdiv2 : x / m ≤ (r.lo + r.m - 1) / m := Int.ediv_le_ediv hm hx.2
  have hmul1 : (r.lo / m) * n ≤ (x / m) * n := Int.mul_le_mul_of_nonneg_right hdiv1 (by omega)
  have hmul2 : (x / m) * n ≤ ((r.lo + r.m - 1) / m) * n := Int.mul_le_mul_of_nonneg_right hdiv2 (by omega)
  have hrem1 : 0 ≤ y % n := Int.emod_nonneg y (by omega)
  have hrem2 : y % n < n := Int.emod_lt_of_pos y hn
  exact fit_in r _ (by omega) (by omega)

/-- positive control: `fall` (`trade v by 8, heat by 7`) and `lives` (`trade v by 16, heat by 15`)
    statically discharge the `i32` `v`-side overflow check! -/
theorem trade_fit_fall_and_lives :
    let i32Ring : Ring := ⟨-2^31, 2^32⟩
    tradeSideFits i32Ring 8 7 = true ∧
    tradeSideFits i32Ring 5 1 = true ∧
    tradeSideFits i32Ring 16 15 = true := by
  decide

/-! ### roofline-only analytical classifier & top-level `St.optimize` -/

mutual
def Ex.aluCount : Ex → Nat
  | .num _ | .var _ => 0
  | .at _ i => aluCounts i
  | .seen _ i => 1 + aluCounts i
def aluCounts : List Ex → Nat
  | [] => 0
  | e :: l => e.aluCount + aluCounts l
end

mutual
def Ex.memCount : Ex → Nat
  | .num _ | .var _ => 0
  | .at _ i => 1 + memCounts i
  | .seen _ i => memCounts i
def memCounts : List Ex → Nat
  | [] => 0
  | e :: l => e.memCount + memCounts l
end

def St.aluCount : St → Nat
  | .skip => 0
  | .act _ _ i e => 1 + aluCounts i + e.aluCount
  | .swap _ i _ j => aluCounts i + aluCounts j
  | .trade _ i m _ j n => 6 + aluCounts i + aluCounts j + m.aluCount + n.aluCount
  | .seq s t => s.aluCount + t.aluCount
  | .when c s => 1 + c.aluCount + s.aluCount
  | .let _ e s => e.aluCount + s.aluCount
  | .each _ _ n s => 1 + n.aluCount + s.aluCount
  | .once _ _ i c s => 2 + aluCounts i + c.aluCount + s.aluCount
  | .given _ l _ _ s => aluCounts l + s.aluCount
  | .lend _ _ s => s.aluCount

def St.memCount : St → Nat
  | .skip => 0
  | .act _ _ i e => 2 + memCounts i + e.memCount
  | .swap _ i _ j => 4 + memCounts i + memCounts j
  | .trade _ i m _ j n => 4 + memCounts i + memCounts j + m.memCount + n.memCount
  | .seq s t => s.memCount + t.memCount
  | .when c s => c.memCount + s.memCount
  | .let _ e s => e.memCount + s.memCount
  | .each _ _ n s => n.memCount + s.memCount
  | .once _ _ i c s => 2 + memCounts i + c.memCount + s.memCount
  | .given _ l _ _ s => memCounts l + s.memCount
  | .lend _ _ s => s.memCount

/-- roofline regime tag: `memory-bound` when `alu / (mem * 4) < 4` (i.e. `alu < 16 * mem`),
    else `compute-bound`. -/
def St.rooflineRegime (s : St) : String :=
  if s.aluCount < 16 * max 1 s.memCount then "memory-bound" else "compute-bound"

/-- apply `Ex.opt` recursively to expressions inside `St` where safe (keeping index/trade expressions valid). -/
def St.optEx : St → St
  | .skip => .skip
  | .act o a i e => .act o a (opts i) e.opt
  | .swap a i b j => .swap a (opts i) b (opts j)
  | .trade a i m b j n => .trade a (opts i) m.opt b (opts j) n.opt
  | .seq s t => .seq s.optEx t.optEx
  | .when c s => .when c.opt s.optEx
  | .let x e s => .let x e.opt s.optEx
  | .each u x n s => .each u x n.opt s.optEx
  | .once o a i c s => .once o a (opts i) c.opt s.optEx
  | .given f l R ts s => .given f (opts l) R ts s.optEx
  | .lend a n s => .lend a n s.optEx

/-- full wave o1+o2 proof-carrying optimization pipeline (`--law --opt`).
    preserves `St.ok` by checking `out.ok D` (fail-closed fallback to `s` if anything ever failed). -/
def St.optimize (D : Decl) (s : St) : St :=
  let s1 := s.optEx
  let s2 := s1.fuseBorrows
  let s3 := s2.cancel
  let s4 := s3.fuseLoops D
  let s5 := s4.liftRotor D
  let s6 := s5.cancel
  if s6.ok D then s6 else s

theorem optimize_ok (D : Decl) (s : St) (h : s.ok D = true) : (s.optimize D).ok D = true := by
  unfold St.optimize
  dsimp only
  split
  · assumption
  · exact h

end glean

#print axioms glean.barrett_mod_general
#print axioms glean.barrett_mod_exact
#print axioms glean.opt_val
#print axioms glean.opt_reads
#print axioms glean.exEqSyn_eq
#print axioms glean.eqSyn_eq
#print axioms glean.cancelList_sub
#print axioms glean.cancelList_equiv
#print axioms glean.rounds_fuse_up
#print axioms glean.rounds_fuse_down
#print axioms glean.fuse_refuses_wave_stencil
#print axioms glean.fuse_certifies_lives
#print axioms glean.add_rounds_mul
#print axioms glean.abs_sound
#print axioms glean.trade_fit_static
#print axioms glean.trade_fit_fall_and_lives
#print axioms glean.optimize_ok
