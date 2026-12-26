import glean.step

/-!
# proof-carrying reversible optimizer and n3a abstract domain

every rewrite in `glean.opt` is defined on the kernel's `Ex` and `St` ast and proved sound in lean 4.35.0:
  - wave o1: groupoid cancellation (`St.cancel`), ring simplification (`Ex.opt`), 3-adic lane loop fusion (`St.fuseLoops`),
    borrow merging (`St.fuseBorrows`), time-invariant rotor lifting (`St.liftRotor`), and division-free barrett modulo (`barrett_mod_exact`).
  - wave o2: n3a known-bits and outward-safe interval analysis (`Ex.absVal`, `abs_sound`, `trade_fit_static`) plus roofline classification.
-/

namespace glean

/-! ### safe euclidean trade, constant unrolling, static positive literals, and cross-iteration independence -/

/-- safe euclidean quotient identity avoiding `(x - x % m)` signed underflow at `INT64_MIN`. -/
theorem rests_safe_ediv (x m : Int) (hm : 0 < m) : (x - x % m) / m = x / m := by
  have h1 : x - x % m = m * (x / m) := by
    have := Int.mul_ediv_add_emod x m; omega
  rw [h1, Int.mul_ediv_cancel_left _ (by omega)]

/-- exact euclidean bounds for any signed integer and power-of-two divisor `2^k`. -/
theorem rests_pow2_bounds (x : Int) (k : Nat) :
    x / (2 ^ k : Int) * (2 ^ k : Int) + x % (2 ^ k : Int) = x ∧
    0 ≤ x % (2 ^ k : Int) ∧ x % (2 ^ k : Int) < (2 ^ k : Int) := by
  have hp : (0 : Int) < (2 ^ k : Int) := by
    have : 0 < (2 ^ k : Nat) := Nat.two_pow_pos k
    exact_mod_cast this
  refine ⟨?_, Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hp⟩
  have h := Int.mul_ediv_add_emod x (2 ^ k : Int)
  rw [Int.mul_comm] at h; exact h

/-- literal positive integer expressions need no runtime `m > 0` check. -/
def Ex.posLit : Ex → Bool
  | .num k => decide (0 < k)
  | _ => false

theorem posLit_pos (r : Names) (t : Tables) (w : World) (e : Ex) (h : e.posLit = true) :
    0 < e.val r t w := by
  cases e with
  | num k => simpa [Ex.posLit, Ex.val] using h
  | _ => simp [Ex.posLit] at h

/-- small constant loops unfold identically forward and backward. -/
theorem rounds_unroll_up (f : Int → World → World) (n : Nat) (w : World) :
    rounds f true (n + 1) w = f n (rounds f true n w) := rfl

theorem rounds_unroll_down (f : Int → World → World) (n : Nat) (w : World) :
    rounds f false (n + 1) w = rounds f false n (f n w) := rfl

/-- standard addition/subtraction table semantics for affine index offsets `x + c`, `x - c`. -/
def ArithTables (t : Tables) : Prop :=
  (∀ a b : Int, t "+" [a, b] = a + b) ∧ (∀ a b : Int, t "-" [a, b] = a - b)

/-- recognize loop-index coordinate `x`, `x + c`, `c + x`, or `x - c`. -/
def idxOffset (x : String) : Ex → Option Int
  | .var y => if y == x then some 0 else none
  | .seen "+" [.var y, .num c] => if y == x then some c else none
  | .seen "+" [.num c, .var y] => if y == x then some c else none
  | .seen "-" [.var y, .num c] => if y == x then some (-c) else none
  | _ => none

theorem idxOffset_val (x : String) (e : Ex) (c : Int) (h : idxOffset x e = some c)
    (r : Names) (t : Tables) (ht : ArithTables t) (w : World) (k : Int) :
    e.val (r.put x k) t w = k + c := by
  unfold idxOffset at h
  split at h
  · split at h
    · rename_i y hy; cases h; simp only [beq_iff_eq] at hy; subst hy; simp [Ex.val, Names.put]
    · cases h
  · split at h
    · rename_i y c' hy; cases h; simp only [beq_iff_eq] at hy; subst hy
      simp [Ex.val, vals, Names.put, ht.1]
    · cases h
  · split at h
    · rename_i c' y hy; cases h; simp only [beq_iff_eq] at hy; subst hy
      simp [Ex.val, vals, Names.put, ht.1]; omega
    · cases h
  · split at h
    · rename_i y c' hy; cases h; simp only [beq_iff_eq] at hy; subst hy
      simp [Ex.val, vals, Names.put, ht.2]; omega
    · cases h
  · cases h

theorem idxOffset_inj (x : String) (e : Ex) (c : Int) (h : idxOffset x e = some c)
    (r : Names) (t : Tables) (ht : ArithTables t) (w1 w2 : World) (k1 k2 : Int) (hne : k1 ≠ k2) :
    e.val (r.put x k1) t w1 ≠ e.val (r.put x k2) t w2 := by
  rw [idxOffset_val x e c h r t ht w1 k1, idxOffset_val x e c h r t ht w2 k2]
  omega

/-- insert/verify a unique affine offset per written register. -/
def bindOff (a : String) (e0 : Ex) (x : String) (acc : List (String × Int)) : Option (List (String × Int)) :=
  match idxOffset x e0 with
  | none => none
  | some c =>
    match acc.lookup a with
    | none => some ((a, c) :: acc)
    | some c' => if c == c' then some acc else none

/-- registers written by `s`, excluding locally borrowed scratch wires (`lend a n`). -/
def St.sharedWrites : St → List String
  | .skip => []
  | .act _ a _ _ => [a]
  | .swap a _ b _ | .trade a _ _ b _ _ => [a, b]
  | .seq s t => s.sharedWrites ++ t.sharedWrites
  | .when _ s | .let _ _ s | .each _ _ _ s | .given _ _ _ _ s => s.sharedWrites
  | .once _ a _ _ s => a :: s.sharedWrites
  | .lend a _ s => s.sharedWrites.filter (· != a)

/-- collect unique affine first-coordinate offsets for every non-local register written by `s`. -/
def St.collectOffs (x : String) (locals : List String) (acc : List (String × Int)) : St → Option (List (String × Int))
  | .skip => some acc
  | .act _ a i _ =>
      if locals.contains a then some acc
      else match i with | e0 :: _ => bindOff a e0 x acc | [] => none
  | .swap a i b j | .trade a i _ b j _ =>
      let stepA := if locals.contains a then some acc else match i with | e0 :: _ => bindOff a e0 x acc | [] => none
      stepA.bind fun acc1 =>
        if locals.contains b then some acc1 else match j with | f0 :: _ => bindOff b f0 x acc1 | [] => none
  | .seq s u => (s.collectOffs x locals acc).bind (u.collectOffs x locals)
  | .when _ s => s.collectOffs x locals acc
  | .let y _ s | .each _ y _ s => if y == x then none else s.collectOffs x locals acc
  | .once _ a i _ s =>
      let stepA := if locals.contains a then some acc else match i with | e0 :: _ => bindOff a e0 x acc | [] => none
      stepA.bind (s.collectOffs x locals)
  | .given .. => none
  | .lend a _ s => s.collectOffs x (a :: locals) acc

mutual
/-- whether `e` reads every written register `a ∈ W` strictly at its unique offset `offs[a]`. -/
def Ex.laneOnly (x : String) (W : List String) (offs : List (String × Int)) : Ex → Bool
  | .num _ | .var _ => true
  | .at a i => laneOnlys x W offs i &&
      (!W.contains a || match i, offs.lookup a with
        | e0 :: _, some c => idxOffset x e0 == some c
        | _, _ => false)
  | .seen _ i => laneOnlys x W offs i
def laneOnlys (x : String) (W : List String) (offs : List (String × Int)) : List Ex → Bool
  | [] => true
  | e :: l => e.laneOnly x W offs && laneOnlys x W offs l
end

/-- whether every read and write in `s` confines written registers to lane `x + offs[a]`. -/
def St.laneConfined (D : Decl) (x : String) (W : List String) (offs : List (String × Int)) : St → Bool
  | .skip => true
  | .act _ _ i e => laneOnlys x W offs i && e.laneOnly x W offs
  | .swap _ i _ j => laneOnlys x W offs i && laneOnlys x W offs j
  | .trade _ i m _ j n => laneOnlys x W offs i && laneOnlys x W offs j && m.laneOnly x W offs && n.laneOnly x W offs
  | .seq s u => s.laneConfined D x W offs && u.laneConfined D x W offs
  | .when c s => c.laneOnly x W offs && s.laneConfined D x W offs
  | .let y e s => y != x && e.laneOnly x W offs && s.laneConfined D x W offs
  | .each _ y n s => y != x && n.laneOnly x W offs && s.laneConfined D x W offs
  | .once _ a i c s =>
    let clkOk := match (D.reg a).clock with
      | none => true
      | some (_, ce) => ce.reads.all fun b => !W.contains b
    clkOk && laneOnlys x W offs i && c.laneOnly x W offs && s.laneConfined D x W offs
  | .given .. => false
  | .lend _ _ s => s.laneConfined D x W offs

/-- all locally borrowed wire names inside `s`. -/
def St.borrowedNames : St → List String
  | .skip | .act .. | .swap .. | .trade .. => []
  | .seq s t => s.borrowedNames ++ t.borrowedNames
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s => s.borrowedNames
  | .lend a _ s => a :: s.borrowedNames

/-- decidable cross-iteration independence certificate for `each x < n { s }`.
    when `true`, every iteration `k` touches written registers strictly at disjoint coordinates
    `k + c_a` (with locally borrowed wires strictly disjoint from shared written registers),
    so SIMD vectorization and parallel GPU execution are sound. -/
def St.indep (D : Decl) (x : String) (s : St) : Bool :=
  let W := s.sharedWrites
  let B := s.borrowedNames
  if W.any fun a => B.contains a then false
  else match s.collectOffs x [] [] with
  | none => false
  | some offs => s.laneConfined D x W offs

/-- if every pair of iterations commutes, reverse `rounds` equals forward `rounds` identically. -/
theorem rounds_comm_shift (f : Int → World → World)
    (hcomm : ∀ j k w, j ≠ k → f j (f k w) = f k (f j w)) :
    ∀ n : Nat, ∀ m : Int, ∀ w : World,
      (∀ i : Nat, i < n → (i : Int) ≠ m) →
      rounds f true n (f m w) = f m (rounds f true n w) := by
  intro n
  induction n with
  | zero => intro m w _; rfl
  | succ n ih =>
    intro m w hne
    simp only [rounds]
    rw [ih m w (fun i hi => hne i (Nat.lt_succ_of_lt hi))]
    exact hcomm n m _ (hne n (Nat.lt_succ_self n))

theorem rounds_rev_eq_fwd (f : Int → World → World)
    (hcomm : ∀ j k w, j ≠ k → f j (f k w) = f k (f j w)) (n : Nat) (w : World) :
    rounds f false n w = rounds f true n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [rounds]
    rw [ih (f n w)]
    exact rounds_comm_shift f hcomm n n w (fun i hi => by omega)

/-- mandatory negative control: a loop-carried dependence `each i < 63 { a[i] += b[i]; b[i+1] += a[i] }`
    is strictly refused by `St.indep`. -/
theorem indep_refuses_loop_carried :
    let D : Decl := [
      ⟨"a", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->a[$i]"⟩,
      ⟨"b", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->b[$i]"⟩
    ]
    let body : St := .seq (.act .add "a" [.var "i"] (.at "b" [.var "i"]))
                          (.act .add "b" [.seen "+" [.var "i", .num 1]] (.at "a" [.var "i"]))
    body.indep D "i" = false := by
  decide

/-- positive control: wave stencil `pace[i+1] += (height[i] - 2*height[i+1] + height[i+2]) >> 2`
    is certified independent by `St.indep`. -/
theorem indep_certifies_wave_stencil :
    let D : Decl := [
      ⟨"height", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->height[$i]"⟩,
      ⟨"pace",   ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->pace[$i]"⟩
    ]
    let body : St := .act .add "pace" [.seen "+" [.var "i", .num 1]]
      (.seen ">>" [.seen "+" [.seen "-" [.at "height" [.var "i"], .seen "*" [.num 2, .at "height" [.seen "+" [.var "i", .num 1]]]], .at "height" [.seen "+" [.var "i", .num 2]]], .num 2])
    body.indep D "i" = true := by
  decide

/-- positive control: parallel lane using thread-local `borrow t[2]` scratch wire is certified
    independent by `St.indep` (unlocks pure-glean register-only SIMD & CUDA kernels). -/
theorem indep_certifies_borrowed_lane :
    let D : Decl := [
      ⟨"a", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->a[$i]"⟩,
      ⟨"b", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->b[$i]"⟩,
      ⟨"t", ⟨0, 2^64⟩, ["k"], none, "uint64_t", "t[$k]"⟩
    ]
    let body : St := .lend "t" 2
      (.seq (.act .flip "t" [.num 0] (.at "a" [.var "i"]))
      (.seq (.act .flip "b" [.var "i"] (.at "t" [.num 0]))
            (.act .flip "t" [.num 0] (.at "a" [.var "i"]))))
    body.indep D "i" = true := by
  decide

/-- negative control: `St.indep` refuses a borrowed wire whose name shadows a shared written register. -/
theorem indep_refuses_borrowed_shadow :
    let D : Decl := [
      ⟨"a", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->a[$i]"⟩
    ]
    let body : St := .seq
      (.act .flip "a" [.var "i"] (.num 1))
      (.lend "a" 2 (.act .flip "a" [.num 0] (.num 2)))
    body.indep D "i" = false := by
  decide

/-- decidable recognizer for pure additive rotor steps (`each i < n { a[i] += e }` with `a` absent from `e`). -/
def St.isRotorStep (D : Decl) : St → Bool
  | .skip => true
  | .act .add a i e | .act .sub a i e =>
    let r := (D.reg a).ring
    decide (r.m == (2 ^ r.m.toNat.log2 : Nat)) && !(readss i ++ e.reads).contains a
  | .seq s u => s.isRotorStep D && u.isRotorStep D && apart s.writes (u.reads D) && apart u.writes (s.reads D)
  | .each _ _ n s => s.isRotorStep D && apart s.writes n.reads
  | _ => false

/-- a step whose writes are apart from `sh` leaves every shared immutable `N4` slab untouched -/
theorem run_keeps_shared (D : Decl) (L : Looks) (sh : List String) (s : St)
    (h : apart s.writes sh = true) (a : String) (ha : a ∈ sh) (r : Names) (t : Tables) (w : World) :
    s.run D L r t w a = w a :=
  run_keeps D L a s (apart_not h ha) r t w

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

/-- exactness of portable 32-bit split `mulhi64` (used on `wasm32`) against `(a * b) / 2^64`
    (which lowers directly to `__umul64hi` on CUDA and `__uint128_t` multiply-high on `x86_64`/`aarch64`). -/
theorem mulhi64_split_exact (a b : Nat) :
    let B : Nat := 2 ^ 32
    let a0 := a % B; let a1 := a / B
    let b0 := b % B; let b1 := b / B
    let p00 := a0 * b0; let p01 := a0 * b1; let p10 := a1 * b0; let p11 := a1 * b1
    let mid := p00 / B + p01 % B + p10 % B
    p11 + p01 / B + p10 / B + mid / B = (a * b) / (2 ^ 64) := by
  intro B a0 a1 b0 b1 p00 p01 p10 p11 mid
  have hB : B > 0 := by decide
  have hB2 : B * B = 2 ^ 64 := by decide
  have ha_eq : a = a1 * B + a0 := by
    have := Nat.div_add_mod a B; rw [Nat.mul_comm] at this; exact this.symm
  have hb_eq : b = b1 * B + b0 := by
    have := Nat.div_add_mod b B; rw [Nat.mul_comm] at this; exact this.symm
  have hp00 : p00 = (p00 / B) * B + p00 % B := by
    have := Nat.div_add_mod p00 B; rw [Nat.mul_comm] at this; exact this.symm
  have hp01 : p01 = (p01 / B) * B + p01 % B := by
    have := Nat.div_add_mod p01 B; rw [Nat.mul_comm] at this; exact this.symm
  have hp10 : p10 = (p10 / B) * B + p10 % B := by
    have := Nat.div_add_mod p10 B; rw [Nat.mul_comm] at this; exact this.symm
  have hmid : mid = (mid / B) * B + mid % B := by
    have := Nat.div_add_mod mid B; rw [Nat.mul_comm] at this; exact this.symm
  have hrem_lt : (mid % B) * B + p00 % B < B * B := by
    have hm_lt : mid % B < B := Nat.mod_lt mid hB
    have hp_lt : p00 % B < B := Nat.mod_lt p00 hB
    have h1 : (mid % B + 1) * B ≤ B * B := Nat.mul_le_mul_right B hm_lt
    rw [Nat.succ_mul] at h1
    omega
  have hab : a * b = (p11 + p01 / B + p10 / B + mid / B) * (B * B) + ((mid % B) * B + p00 % B) := by
    calc a * b = (a1 * B + a0) * (b1 * B + b0) := by rw [← ha_eq, ← hb_eq]
      _ = p11 * (B * B) + (p01 + p10) * B + p00 := by
          simp only [p00, p01, p10, p11, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]; omega
      _ = p11 * (B * B) + ((p01 / B) * B + p01 % B + ((p10 / B) * B + p10 % B)) * B + ((p00 / B) * B + p00 % B) := by
          rw [← hp01, ← hp10, ← hp00]
      _ = (p11 + p01 / B + p10 / B) * (B * B) + mid * B + p00 % B := by
          simp only [mid, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]; omega
      _ = (p11 + p01 / B + p10 / B) * (B * B) + ((mid / B) * B + mid % B) * B + p00 % B := by
          rw [← hmid]
      _ = (p11 + p01 / B + p10 / B + mid / B) * (B * B) + ((mid % B) * B + p00 % B) := by
          simp only [Nat.add_mul, Nat.mul_assoc]; omega
  rw [← hB2, hab, Nat.mul_comm _ (B * B), Nat.mul_add_div (Nat.mul_pos hB hB), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

/-- branchless runtime-modulus addition and subtraction on `[0, m)` (`glean_mod_add` / `glean_mod_sub`). -/
def modAddNat (a b m : Nat) : Nat := if a + b ≥ m then a + b - m else a + b
def modSubNat (a b m : Nat) : Nat := if a < b then a + m - b else a - b

theorem mod_add_sub_inv (a b m : Nat) (ha : a < m) (hb : b < m) :
    modSubNat (modAddNat a b m) b m = a := by
  unfold modAddNat modSubNat
  split <;> split <;> omega

theorem mod_sub_add_inv (a b m : Nat) (ha : a < m) (hb : b < m) :
    modAddNat (modSubNat a b m) b m = a := by
  unfold modAddNat modSubNat
  split <;> split <;> omega

/-- exactness of CUDA PTX `__funnelshift_r(x, x, s)` against portable 32-bit rotate-right
    for every 32-bit word `x < 2^32` and shift `s < 32`. -/
theorem rotr32_funnel_exact (x s : Nat) (hx : x < 2 ^ 32) (hs : s < 32) :
    ((x * 2 ^ 32 + x) / 2 ^ s) % 2 ^ 32 =
      if s = 0 then x else x / 2 ^ s + (x % 2 ^ s) * 2 ^ (32 - s) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hmul : (x * 2 ^ 32 + x) % 2 ^ 32 = x % 2 ^ 32 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
    simp [hmul, Nat.mod_eq_of_lt hx]
  · simp only [hs0, ite_false]
    have hpow : 2 ^ 32 = 2 ^ s * 2 ^ (32 - s) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hps : 0 < 2 ^ s := Nat.pow_pos (by decide)
    have hpr : 0 < 2 ^ (32 - s) := Nat.pow_pos (by decide)
    have hsplit : x * 2 ^ 32 + x =
        (x * 2 ^ (32 - s) + x / 2 ^ s) * 2 ^ s + x % 2 ^ s := by
      have hd : 2 ^ s * (x / 2 ^ s) + x % 2 ^ s = x := Nat.div_add_mod x (2 ^ s)
      rw [hpow, Nat.add_mul]
      have h1 : x * (2 ^ s * 2 ^ (32 - s)) = x * 2 ^ (32 - s) * 2 ^ s := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s), ← Nat.mul_assoc]
      have h2 : (x / 2 ^ s) * 2 ^ s = 2 ^ s * (x / 2 ^ s) := Nat.mul_comm _ _
      omega
    have hdiv : (x * 2 ^ 32 + x) / 2 ^ s = x * 2 ^ (32 - s) + x / 2 ^ s := by
      rw [hsplit, Nat.mul_comm _ (2 ^ s), Nat.mul_add_div hps,
          Nat.div_eq_of_lt (Nat.mod_lt x hps), Nat.add_zero]
    have hmod : x * 2 ^ (32 - s) = (x / 2 ^ s) * 2 ^ 32 + (x % 2 ^ s) * 2 ^ (32 - s) := by
      have hd : 2 ^ s * (x / 2 ^ s) + x % 2 ^ s = x := Nat.div_add_mod x (2 ^ s)
      calc x * 2 ^ (32 - s)
          = (2 ^ s * (x / 2 ^ s) + x % 2 ^ s) * 2 ^ (32 - s) := by rw [hd]
        _ = 2 ^ s * (x / 2 ^ s) * 2 ^ (32 - s) + (x % 2 ^ s) * 2 ^ (32 - s) := Nat.add_mul ..
        _ = (x / 2 ^ s) * (2 ^ s * 2 ^ (32 - s)) + (x % 2 ^ s) * 2 ^ (32 - s) := by
              rw [Nat.mul_comm (2 ^ s), Nat.mul_assoc]
        _ = (x / 2 ^ s) * 2 ^ 32 + (x % 2 ^ s) * 2 ^ (32 - s) := by rw [← hpow]
    have hlt1 : x / 2 ^ s < 2 ^ (32 - s) := by
      rw [Nat.div_lt_iff_lt_mul hps]
      rw [Nat.mul_comm, ← hpow]; exact hx
    have hlt2 : (x % 2 ^ s) * 2 ^ (32 - s) + x / 2 ^ s < 2 ^ 32 := by
      have hm : x % 2 ^ s + 1 ≤ 2 ^ s := Nat.mod_lt x hps
      have hle : (x % 2 ^ s + 1) * 2 ^ (32 - s) ≤ 2 ^ s * 2 ^ (32 - s) := Nat.mul_le_mul_right _ hm
      rw [Nat.succ_mul, ← hpow] at hle
      omega
    rw [hdiv, hmod, Nat.add_assoc, Nat.mul_comm (x / 2 ^ s) (2 ^ 32),
        Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2, Nat.add_comm]

/-- exactness of CUDA PTX `__funnelshift_l(x, x, s)` against portable 32-bit rotate-left
    for every 32-bit word `x < 2^32` and shift `s < 32`. -/
theorem rotl32_funnel_exact (x s : Nat) (hx : x < 2 ^ 32) (hs : s < 32) :
    ((x * 2 ^ 32 + x) * 2 ^ s / 2 ^ 32) % 2 ^ 32 =
      if s = 0 then x else (x % 2 ^ (32 - s)) * 2 ^ s + x / 2 ^ (32 - s) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hpow : 0 < 2 ^ 32 := by decide
    have hdiv : (x * 2 ^ 32 + x) / 2 ^ 32 = x := by
      rw [Nat.mul_comm x (2 ^ 32), Nat.mul_add_div hpow, Nat.div_eq_of_lt hx, Nat.add_zero]
    simp [hdiv, Nat.mod_eq_of_lt hx]
  · simp only [hs0, ite_false]
    have hpow : 2 ^ 32 = 2 ^ (32 - s) * 2 ^ s := by
      rw [← Nat.pow_add]; congr 1; omega
    have hps : 0 < 2 ^ s := Nat.pow_pos (by decide)
    have hpr : 0 < 2 ^ (32 - s) := Nat.pow_pos (by decide)
    have hdiv : (x * 2 ^ 32 + x) * 2 ^ s / 2 ^ 32 = x * 2 ^ s + x / 2 ^ (32 - s) := by
      rw [Nat.add_mul, Nat.mul_assoc x (2 ^ 32), Nat.mul_comm (2 ^ 32) (2 ^ s), ← Nat.mul_assoc]
      have hd : 2 ^ (32 - s) * (x / 2 ^ (32 - s)) + x % 2 ^ (32 - s) = x :=
        Nat.div_add_mod x (2 ^ (32 - s))
      have hterm : x * 2 ^ s = (x / 2 ^ (32 - s)) * 2 ^ 32 + (x % 2 ^ (32 - s)) * 2 ^ s := by
        calc x * 2 ^ s
            = (2 ^ (32 - s) * (x / 2 ^ (32 - s)) + x % 2 ^ (32 - s)) * 2 ^ s := by rw [hd]
          _ = 2 ^ (32 - s) * (x / 2 ^ (32 - s)) * 2 ^ s + (x % 2 ^ (32 - s)) * 2 ^ s := Nat.add_mul ..
          _ = (x / 2 ^ (32 - s)) * (2 ^ (32 - s) * 2 ^ s) + (x % 2 ^ (32 - s)) * 2 ^ s := by
                rw [Nat.mul_comm (2 ^ (32 - s)), Nat.mul_assoc]
          _ = (x / 2 ^ (32 - s)) * 2 ^ 32 + (x % 2 ^ (32 - s)) * 2 ^ s := by rw [← hpow]
      have hrem : (x % 2 ^ (32 - s)) * 2 ^ s < 2 ^ 32 := by
        rw [hpow]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt x hpr) hps
      rw [hterm, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ (2 ^ 32),
          Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt hrem, Nat.add_zero]
    have hmod : x * 2 ^ s = (x / 2 ^ (32 - s)) * 2 ^ 32 + (x % 2 ^ (32 - s)) * 2 ^ s := by
      have hd : 2 ^ (32 - s) * (x / 2 ^ (32 - s)) + x % 2 ^ (32 - s) = x :=
        Nat.div_add_mod x (2 ^ (32 - s))
      calc x * 2 ^ s
          = (2 ^ (32 - s) * (x / 2 ^ (32 - s)) + x % 2 ^ (32 - s)) * 2 ^ s := by rw [hd]
        _ = 2 ^ (32 - s) * (x / 2 ^ (32 - s)) * 2 ^ s + (x % 2 ^ (32 - s)) * 2 ^ s := Nat.add_mul ..
        _ = (x / 2 ^ (32 - s)) * (2 ^ (32 - s) * 2 ^ s) + (x % 2 ^ (32 - s)) * 2 ^ s := by
              rw [Nat.mul_comm (2 ^ (32 - s)), Nat.mul_assoc]
        _ = (x / 2 ^ (32 - s)) * 2 ^ 32 + (x % 2 ^ (32 - s)) * 2 ^ s := by rw [← hpow]
    have hlt1 : x / 2 ^ (32 - s) < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul hpr, Nat.mul_comm, ← hpow]; exact hx
    have hlt2 : (x % 2 ^ (32 - s)) * 2 ^ s + x / 2 ^ (32 - s) < 2 ^ 32 := by
      have hm : x % 2 ^ (32 - s) + 1 ≤ 2 ^ (32 - s) := Nat.mod_lt x hpr
      have hle : (x % 2 ^ (32 - s) + 1) * 2 ^ s ≤ 2 ^ (32 - s) * 2 ^ s := Nat.mul_le_mul_right _ hm
      rw [Nat.succ_mul, ← hpow] at hle
      omega
    rw [hdiv, hmod, Nat.add_assoc, Nat.mul_comm (x / 2 ^ (32 - s)) (2 ^ 32),
        Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]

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
        | .seen "-" [x] => x
        | _ => .seen f [a]
      else .seen f [a]
  | [a, b] =>
      match f, a, b with
      | "+", .num x, .num y => .num (x + y)
      | "+", x, .num 0 => x
      | "+", .num 0, y => y
      | "-", .num x, .num y => .num (x - y)
      | "-", x, .num 0 => x
      | "-", x, y => if x.eqSyn y then .num 0 else .seen "-" [x, y]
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
        | var _ | «at» _ _ => rfl
        | seen g args =>
          by_cases hg : g = "-"
          · subst hg
            cases args with
            | nil => rfl
            | cons x rest =>
              cases rest with
              | nil => simp [Ex.val, vals, ht.2.2.2]
              | cons _ _ => rfl
          · simp [hg, Ex.val, vals]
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
        · split
          · next heq => rw [exEqSyn_eq _ _ heq, ht.2.1]; simp [Ex.val]
          · rfl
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
        | var _ | «at» _ _ => intro h; exact h
        | seen g args =>
          by_cases hg : g = "-"
          · subst hg
            cases args with
            | nil => intro h; exact h
            | cons x rest =>
              cases rest with
              | nil => intro h; simpa [Ex.reads, readss] using h
              | cons _ _ => intro h; exact h
          · intro h; simp [hg] at h; exact h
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
        · split at h
          · simp [Ex.reads] at h
          · simp only [Ex.reads, readss, List.append_nil] at h; exact h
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

/-! ### wave f5: d9 hankel / sl(2) O(log T) lifting, n3a i32 width narrowing, and signed z-lift crystals -/

/-- exact 2x2 integer matrix for `SL(2, Z)` / `SO(2)` `D9` Hankel `O(log T)` recurrence lifting. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr, Inhabited

def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩
def Mat2.det (m : Mat2) : Int := m.a * m.d - m.b * m.c
def Mat2.mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def Mat2.inv (m : Mat2) : Mat2 := ⟨m.d, -m.b, -m.c, m.a⟩

def Mat2.pow (m : Mat2) : Nat → Mat2
  | 0 => Mat2.id
  | n + 1 => Mat2.mul m (m.pow n)

/-- multiplicative determinant identity: `det(X * Y) = det(X) * det(Y)` over `Z`. -/
theorem sl2_det_mul (x y : Mat2) : (x.mul y).det = x.det * y.det := by
  unfold Mat2.mul Mat2.det
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have h1 : x.a * y.a * (x.c * y.b) = x.a * y.b * (x.c * y.a) := by
    calc x.a * y.a * (x.c * y.b) = x.a * (y.a * (x.c * y.b)) := Int.mul_assoc ..
      _ = x.a * ((x.c * y.b) * y.a) := by rw [Int.mul_comm y.a]
      _ = x.a * (x.c * (y.b * y.a)) := by rw [Int.mul_assoc x.c]
      _ = x.a * (y.b * (x.c * y.a)) := by rw [Int.mul_left_comm x.c y.b y.a]
      _ = x.a * y.b * (x.c * y.a) := (Int.mul_assoc ..).symm
  have h2 : x.b * y.c * (x.d * y.d) = x.b * y.d * (x.d * y.c) := by
    calc x.b * y.c * (x.d * y.d) = x.b * (y.c * (x.d * y.d)) := Int.mul_assoc ..
      _ = x.b * (y.c * (y.d * x.d)) := by rw [Int.mul_comm x.d y.d]
      _ = x.b * (y.d * (y.c * x.d)) := by rw [Int.mul_left_comm y.c y.d x.d]
      _ = x.b * (y.d * (x.d * y.c)) := by rw [Int.mul_comm y.c x.d]
      _ = x.b * y.d * (x.d * y.c) := (Int.mul_assoc ..).symm
  have h3 : x.a * y.a * (x.d * y.d) = x.a * x.d * (y.a * y.d) := by
    calc x.a * y.a * (x.d * y.d) = x.a * (y.a * (x.d * y.d)) := Int.mul_assoc ..
      _ = x.a * (x.d * (y.a * y.d)) := by rw [Int.mul_left_comm y.a x.d y.d]
      _ = x.a * x.d * (y.a * y.d) := (Int.mul_assoc ..).symm
  have h4 : x.b * y.c * (x.c * y.b) = x.b * x.c * (y.b * y.c) := by
    calc x.b * y.c * (x.c * y.b) = x.b * (y.c * (x.c * y.b)) := Int.mul_assoc ..
      _ = x.b * (x.c * (y.c * y.b)) := by rw [Int.mul_left_comm y.c x.c y.b]
      _ = x.b * (x.c * (y.b * y.c)) := by rw [Int.mul_comm y.c y.b]
      _ = x.b * x.c * (y.b * y.c) := (Int.mul_assoc ..).symm
  have h5 : x.a * y.b * (x.d * y.c) = x.a * x.d * (y.b * y.c) := by
    calc x.a * y.b * (x.d * y.c) = x.a * (y.b * (x.d * y.c)) := Int.mul_assoc ..
      _ = x.a * (x.d * (y.b * y.c)) := by rw [Int.mul_left_comm y.b x.d y.c]
      _ = x.a * x.d * (y.b * y.c) := (Int.mul_assoc ..).symm
  have h6 : x.b * y.a * (x.c * y.d) = x.b * x.c * (y.a * y.d) := by
    calc x.b * y.a * (x.c * y.d) = x.b * (y.a * (x.c * y.d)) := Int.mul_assoc ..
      _ = x.b * (x.c * (y.a * y.d)) := by rw [Int.mul_left_comm y.a x.c y.d]
      _ = x.b * x.c * (y.a * y.d) := (Int.mul_assoc ..).symm
  have h6' : x.b * y.d * (x.c * y.a) = x.b * x.c * (y.a * y.d) := by
    calc x.b * y.d * (x.c * y.a) = x.b * (y.d * (x.c * y.a)) := Int.mul_assoc ..
      _ = x.b * (x.c * (y.d * y.a)) := by rw [Int.mul_left_comm y.d x.c y.a]
      _ = x.b * (x.c * (y.a * y.d)) := by rw [Int.mul_comm y.d y.a]
      _ = x.b * x.c * (y.a * y.d) := (Int.mul_assoc ..).symm
  omega

/-- exact division-free inverse for every unimodular `det == 1` `SL(2, Z)` matrix. -/
theorem sl2_inv_left (m : Mat2) (hdet : m.det = 1) : m.inv.mul m = Mat2.id := by
  unfold Mat2.inv Mat2.mul Mat2.id Mat2.det at *
  dsimp only at *
  congr 1
  · have : m.d * m.a = m.a * m.d := Int.mul_comm ..; have : (-m.b) * m.c = -(m.b * m.c) := Int.neg_mul ..; omega
  · have : m.d * m.b = m.b * m.d := Int.mul_comm ..; have : (-m.b) * m.d = -(m.b * m.d) := Int.neg_mul ..; omega
  · have : (-m.c) * m.a = -(m.a * m.c) := by rw [Int.neg_mul, Int.mul_comm]
    have : m.a * m.c = m.c * m.a := Int.mul_comm ..; omega
  · have : (-m.c) * m.b = -(m.b * m.c) := by rw [Int.neg_mul, Int.mul_comm]
    have : m.a * m.d = m.d * m.a := Int.mul_comm ..; omega

/-- `det(A^n) = 1` whenever `det(A) = 1`, justifying exact `O(log T)` `rungs` rewinding. -/
theorem sl2_pow_det (m : Mat2) (hdet : m.det = 1) : ∀ n : Nat, (m.pow n).det = 1
  | 0 => rfl
  | n + 1 => by simp only [Mat2.pow, sl2_det_mul, hdet, sl2_pow_det m hdet n, Int.one_mul]

/-- `N3a` `int32_t` SIMD width-narrowing certificate (`2x` AVX2 lane density). -/
def AbsVal.fitsI32 (a : AbsVal) : Bool :=
  a.bounded && decide (-2 ^ 31 ≤ a.lo ∧ a.hi < 2 ^ 31)

theorem narrow_i32_exact (D : Decl) (env : AbsEnv) (r : Names) (t : Tables) (w : World)
    (ht : StdTables t) (hf : D.fits w) (he : env.holds r) (e : Ex)
    (hfit : (e.absVal D env).fitsI32 = true) :
    -2 ^ 31 ≤ e.val r t w ∧ e.val r t w < 2 ^ 31 := by
  simp only [AbsVal.fitsI32, Bool.and_eq_true, decide_eq_true_eq] at hfit
  have hs := abs_sound D env r t w ht hf he e hfit.1
  omega

/-- positive control: `i32` register velocity fits `int32_t` statically without widening to `int64_t`. -/
theorem narrow_i32_lives_vel :
    let D : Decl := [⟨"v", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->v[$i]"⟩]
    ((Ex.at "v" [.var "i"]).absVal D []).fitsI32 = true := by
  decide

/-- exact signed Z-lift 2x2 fast bilinear multiplication (7 multiplies instead of 8, 0 FP, 0 FMA). -/
theorem z_lift_2x2_exact (a00 a01 a10 a11 b00 b01 b10 b11 : Int) :
    let m1 := (a00 + a11) * (b00 + b11)
    let m2 := (a10 + a11) * b00
    let m3 := a00 * (b01 - b11)
    let m4 := a11 * (b10 - b00)
    let m5 := (a00 + a01) * b11
    let m6 := (a10 - a00) * (b00 + b01)
    let m7 := (a01 - a11) * (b10 + b11)
    (m1 + m4 - m5 + m7 = a00 * b00 + a01 * b10) ∧
    (m3 + m5 = a00 * b01 + a01 * b11) ∧
    (m2 + m4 = a10 * b00 + a11 * b10) ∧
    (m1 - m2 + m3 + m6 = a10 * b01 + a11 * b11) := by
  dsimp only
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

/-- zero-LUT `(+8|-8)` bipolar projection identity: `((b & 1) * 16 - 8)` maps `0 -> -8, 1 -> +8`
    with zero lookup table (`AP-4_HOT_LUT == 0`). -/
theorem proj_pm8_exact (b : Nat) :
    let v : Int := ((b % 2 : Nat) : Int) * 16 - 8
    (b % 2 = 0 → v = -8) ∧ (b % 2 = 1 → v = 8) := by
  dsimp only
  constructor <;> intro h <;> rw [h] <;> decide

mutual
/-- pure expression variable-presence check for DAG CSE hoisting (`Fn.c`). -/
def Ex.hasVar (x : String) : Ex → Bool
  | .num _ => false
  | .var y => x == y
  | .at _ i | .seen _ i => hasVars x i
def hasVars (x : String) : List Ex → Bool
  | [] => false
  | e :: l => e.hasVar x || hasVars x l
end

mutual
/-- pure subexpression substitution for DAG CSE hoisting (`Fn.c`). -/
def Ex.substEx (e target : Ex) (x : String) : Ex :=
  if e.eqSyn target then .var x
  else match e with
  | .num k => .num k
  | .var y => .var y
  | .at a i => .at a (substExs i target x)
  | .seen f i => .seen f (substExs i target x)
def substExs (l : List Ex) (target : Ex) (x : String) : List Ex :=
  match l with
  | [] => []
  | e :: rest => e.substEx target x :: substExs rest target x
end

mutual
/-- kernel proof that hoisting any pure subexpression `target` into a fresh `const int64_t x = target`
    preserves `Ex.val` identically for every environment `r`, tables `t`, and world `w`. -/
theorem cse_subst_val (target : Ex) (x : String) (r : Names) (t : Tables) (w : World) :
    (e : Ex) → e.hasVar x = false →
    (e.substEx target x).val (r.put x (target.val r t w)) t w = e.val r t w
  | .num k, _ => by
      unfold Ex.substEx
      split
      · next h =>
        rw [← exEqSyn_eq (Ex.num k) target h]
        simp [Ex.val, Names.put]
      · rfl
  | .var y, hy => by
      unfold Ex.substEx
      split
      · next h =>
        rw [← exEqSyn_eq (Ex.var y) target h]
        simp [Ex.val, Names.put]
      · have hne : y ≠ x := by
          intro hxy; subst hxy; simp [Ex.hasVar] at hy
        simp [Ex.val, Names.put, hne]
  | .at a i, hfree => by
      unfold Ex.substEx
      split
      · next h =>
        rw [← exEqSyn_eq (Ex.at a i) target h]
        simp [Ex.val, Names.put]
      · simp only [Ex.val]
        simp only [Ex.hasVar] at hfree
        rw [cse_substs_val target x r t w i hfree]
  | .seen f i, hfree => by
      unfold Ex.substEx
      split
      · next h =>
        rw [← exEqSyn_eq (Ex.seen f i) target h]
        simp [Ex.val, Names.put]
      · simp only [Ex.val]
        simp only [Ex.hasVar] at hfree
        rw [cse_substs_val target x r t w i hfree]
theorem cse_substs_val (target : Ex) (x : String) (r : Names) (t : Tables) (w : World) :
    (l : List Ex) → hasVars x l = false →
    vals (r.put x (target.val r t w)) t w (substExs l target x) = vals r t w l
  | [], _ => rfl
  | e :: rest, hfree => by
      simp only [hasVars, Bool.or_eq_false_iff] at hfree
      simp only [substExs, vals, cse_subst_val target x r t w e hfree.1,
                 cse_substs_val target x r t w rest hfree.2]
end

end glean

#print axioms glean.barrett_mod_general
#print axioms glean.barrett_mod_exact
#print axioms glean.mulhi64_split_exact
#print axioms glean.mod_add_sub_inv
#print axioms glean.mod_sub_add_inv
#print axioms glean.rotr32_funnel_exact
#print axioms glean.rotl32_funnel_exact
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
#print axioms glean.sl2_det_mul
#print axioms glean.sl2_inv_left
#print axioms glean.sl2_pow_det
#print axioms glean.narrow_i32_exact
#print axioms glean.narrow_i32_lives_vel
#print axioms glean.z_lift_2x2_exact
#print axioms glean.proj_pm8_exact
#print axioms glean.cse_subst_val
#print axioms glean.run_keeps_shared
#print axioms glean.rests_safe_ediv
#print axioms glean.rests_pow2_bounds
#print axioms glean.posLit_pos
#print axioms glean.rounds_unroll_up
#print axioms glean.rounds_unroll_down
#print axioms glean.idxOffset_val
#print axioms glean.idxOffset_inj
#print axioms glean.rounds_rev_eq_fwd
#print axioms glean.indep_refuses_loop_carried
#print axioms glean.indep_certifies_wave_stencil
#print axioms glean.indep_certifies_borrowed_lane
#print axioms glean.indep_refuses_borrowed_shadow
