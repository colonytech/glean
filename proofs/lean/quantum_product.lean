import quantum_coeff

namespace Glean.Quantum.WideProduct

open NatLimbs leanonme.cavity_core

def half : Nat := 2 ^ 32

private theorem half_positive : 0 < half := by decide
private theorem base_split : half * half = base := by decide

def product_parts (a b : Nat) : Nat × Nat :=
  let p00 := (a % half) * (b % half)
  let p01 := (a % half) * (b / half)
  let p10 := (a / half) * (b % half)
  let p11 := (a / half) * (b / half)
  let middle := p00 / half + p01 % half + p10 % half
  (p00 % half + half * (middle % half), p11 + p01 / half + p10 / half + middle / half)

theorem product_parts_exact (a b : Nat) :
    (product_parts a b).1 + base * (product_parts a b).2 = a * b := by
  let p00 := (a % half) * (b % half)
  let p01 := (a % half) * (b / half)
  let p10 := (a / half) * (b % half)
  let p11 := (a / half) * (b / half)
  let middle := p00 / half + p01 % half + p10 % half
  have middle_split := Nat.mod_add_div middle half
  have p00_split := Nat.mod_add_div p00 half
  have p01_split := Nat.mod_add_div p01 half
  have p10_split := Nat.mod_add_div p10 half
  have a_split := Nat.mod_add_div a half
  have b_split := Nat.mod_add_div b half
  change p00 % half + half * (middle % half) +
    base * (p11 + p01 / half + p10 / half + middle / half) = a * b
  rw [← base_split]
  calc
    _ = p00 % half + half * middle + (half * half) * (p11 + p01 / half + p10 / half) := by grind
    _ = p00 + half * p01 + half * p10 + (half * half) * p11 := by
      dsimp only [middle]
      grind
    _ = (a % half + half * (a / half)) * (b % half + half * (b / half)) := by
      dsimp only [p00, p01, p10, p11]
      grind
    _ = a * b := by rw [a_split, b_split]

theorem product_parts_bounds (a b : Nat) (a_bound : a < base) (b_bound : b < base) :
    (product_parts a b).1 < base ∧ (product_parts a b).2 < base := by
  have half_eq : half = 4294967296 := rfl
  have base_eq : base = 18446744073709551616 := rfl
  constructor
  · unfold product_parts
    dsimp only
    have p_low := Nat.mod_lt ((a % half) * (b % half)) half_positive
    have middle_low := Nat.mod_lt
      ((a % half) * (b % half) / half + (a % half * (b / half)) % half +
        (a / half * (b % half)) % half) half_positive
    rw [half_eq] at p_low middle_low ⊢
    rw [base_eq]
    omega
  · have product_bound := Nat.mul_lt_mul_of_lt_of_le a_bound (Nat.le_of_lt b_bound) base_positive
    have exact_product := product_parts_exact a b
    rw [base_eq] at product_bound exact_product ⊢
    omega

/-- the same four 32-by-32 products and one bounded split as the native part. -/
def word_product (a b : UInt64) : UInt64 × UInt64 :=
  let h : UInt64 := 4294967296
  let p00 := (a % h) * (b % h)
  let p01 := (a % h) * (b / h)
  let p10 := (a / h) * (b % h)
  let p11 := (a / h) * (b / h)
  let middle := p00 / h + p01 % h + p10 % h
  (p00 % h + h * (middle % h), p11 + p01 / h + p10 / h + middle / h)

private theorem half_product_bound {a b : Nat} (x : a < half) (y : b < half) : a * b < base := by
  rw [← base_split]
  exact Nat.mul_lt_mul_of_lt_of_le x (Nat.le_of_lt y) half_positive

theorem word_product_parts (a b : UInt64) :
    ((word_product a b).1.toNat, (word_product a b).2.toNat) = product_parts a.toNat b.toNat := by
  let al := a.toNat % half
  let ah := a.toNat / half
  let bl := b.toNat % half
  let bh := b.toNat / half
  let p00 := al * bl
  let p01 := al * bh
  let p10 := ah * bl
  let p11 := ah * bh
  let middle := p00 / half + p01 % half + p10 % half
  have al_bound : al < half := Nat.mod_lt _ half_positive
  have bl_bound : bl < half := Nat.mod_lt _ half_positive
  have ah_bound : ah < half := (Nat.div_lt_iff_lt_mul half_positive).mpr (base_split.symm ▸ a.toNat_lt)
  have bh_bound : bh < half := (Nat.div_lt_iff_lt_mul half_positive).mpr (base_split.symm ▸ b.toNat_lt)
  have p00_bound : p00 < base := half_product_bound al_bound bl_bound
  have p01_bound : p01 < base := half_product_bound al_bound bh_bound
  have p10_bound : p10 < base := half_product_bound ah_bound bl_bound
  have p11_bound : p11 < base := half_product_bound ah_bound bh_bound
  have h : (4294967296 : UInt64).toNat = half := rfl
  have middle_bound : middle < base := by
    have p00_high : p00 / half < half := (Nat.div_lt_iff_lt_mul half_positive).mpr (base_split.symm ▸ p00_bound)
    have p01_low := Nat.mod_lt p01 half_positive
    have p10_low := Nat.mod_lt p10 half_positive
    have half_eq : half = 4294967296 := rfl
    rw [half_eq] at p00_high p01_low p10_low
    change p00 / 4294967296 + p01 % 4294967296 + p10 % 4294967296 < 18446744073709551616
    omega
  obtain ⟨low_bound, high_bound⟩ := product_parts_bounds a.toNat b.toNat a.toNat_lt b.toNat_lt
  change p00 % half + half * (middle % half) < base at low_bound
  change p11 + p01 / half + p10 / half + middle / half < base at high_bound
  have low_product_bound : half * (middle % half) < base := by
    rw [← base_split]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ half_positive) half_positive
  have middle_pair : p00 / half + p01 % half < base :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) middle_bound
  have high_pair : p11 + p01 / half < base :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) high_bound)
  have high_triple : p11 + p01 / half + p10 / half < base :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) high_bound
  simp only [word_product, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, h]
  change
    (((p00 % base) % half + half * ((((p00 % base) / half + (p01 % base) % half) % base +
        (p10 % base) % half) % base % half) % base) % base,
      (((p11 % base + (p01 % base) / half) % base + (p10 % base) / half) % base +
        ((((p00 % base) / half + (p01 % base) % half) % base + (p10 % base) % half) % base) / half) % base) =
    (p00 % half + half * (middle % half), p11 + p01 / half + p10 / half + middle / half)
  rw [Nat.mod_eq_of_lt p00_bound, Nat.mod_eq_of_lt p01_bound, Nat.mod_eq_of_lt p10_bound,
    Nat.mod_eq_of_lt p11_bound, Nat.mod_eq_of_lt middle_pair, Nat.mod_eq_of_lt middle_bound,
    Nat.mod_eq_of_lt low_product_bound, Nat.mod_eq_of_lt low_bound, Nat.mod_eq_of_lt high_pair,
    Nat.mod_eq_of_lt high_triple, Nat.mod_eq_of_lt high_bound]

theorem word_product_exact (a b : UInt64) :
    (word_product a b).1.toNat + base * (word_product a b).2.toNat = a.toNat * b.toNat := by
  have h := word_product_parts a b
  rw [show (word_product a b).1.toNat = (product_parts a.toNat b.toNat).1 from congrArg Prod.fst h,
    show (word_product a b).2.toNat = (product_parts a.toNat b.toNat).2 from congrArg Prod.snd h]
  exact product_parts_exact _ _

/-- the value of a product row after joining exact low and high words. -/
def row_product (a : UInt64) : List UInt64 → Nat
  | [] => 0
  | b :: bs =>
    let p := word_product a b
    p.1.toNat + base * p.2.toNat + base * row_product a bs

def schoolbook (a b : List UInt64) : Nat := match a with
  | [] => 0
  | w :: ws => row_product w b + base * schoolbook ws b

def word_value (words : List UInt64) : Nat := decode (words.map UInt64.toNat)

theorem row_product_exact (a : UInt64) (b : List UInt64) :
    row_product a b = a.toNat * word_value b := by
  induction b with
  | nil => simp [row_product, word_value, decode]
  | cons b bs ih =>
    rw [row_product, word_product_exact, ih]
    change a.toNat * b.toNat + base * (a.toNat * word_value bs) =
      a.toNat * (b.toNat + base * word_value bs)
    grind

theorem schoolbook_exact (a b : List UInt64) : schoolbook a b = word_value a * word_value b := by
  induction a with
  | nil => simp [schoolbook, word_value, decode]
  | cons w ws ih =>
    rw [schoolbook, row_product_exact, ih]
    change w.toNat * word_value b + base * (word_value ws * word_value b) =
      (w.toNat + base * word_value ws) * word_value b
    grind

private theorem word_value_limbs (x : List Nat) (bound : ∀ d ∈ x, d < base) :
    word_value (x.map UInt64.ofNat) = decode x := by
  induction x with
  | nil => rfl
  | cons d ds ih =>
    change (UInt64.ofNat d).toNat + base * word_value (ds.map UInt64.ofNat) = d + base * decode ds
    rw [UInt64.toNat_ofNat_of_lt' (bound d List.mem_cons_self),
      ih (fun v member => bound v (List.mem_cons_of_mem _ member))]

def signed_product (x y : Coeff.Signed) : Coeff.Signed :=
  Coeff.from_parts (x.negative != y.negative)
    (schoolbook (x.limbs.map UInt64.ofNat) (y.limbs.map UInt64.ofNat))

theorem signed_product_exact (x y : Coeff.Signed) :
    Coeff.value (signed_product x y) = Coeff.value x * Coeff.value y := by
  rw [signed_product, Coeff.value_from_parts, schoolbook_exact,
    word_value_limbs x.limbs x.normalized.1, word_value_limbs y.limbs y.normalized.1]
  cases sx : x.negative <;> cases sy : y.negative <;>
    simp [Coeff.value, sx, sy, Int.natCast_mul, Int.neg_mul, Int.mul_neg]

structure SignedAmp where
  a : Coeff.Signed
  b : Coeff.Signed
  c : Coeff.Signed
  d : Coeff.Signed

def SignedAmp.value (x : SignedAmp) : Amp :=
  ⟨Coeff.value x.a, Coeff.value x.b, Coeff.value x.c, Coeff.value x.d⟩

def SignedAmp.pack (x : Amp) : SignedAmp :=
  ⟨Coeff.pack x.a, Coeff.pack x.b, Coeff.pack x.c, Coeff.pack x.d⟩

theorem SignedAmp.value_pack (x : Amp) : (SignedAmp.pack x).value = x := by
  cases x
  simp [SignedAmp.pack, SignedAmp.value, Coeff.value_pack]

/-- exactly the four polynomial coordinates of the existing materialized amp. -/
def SignedAmp.mul (x y : SignedAmp) : SignedAmp :=
  let p := signed_product
  let add := Coeff.add
  let sub := Coeff.subtract
  ⟨sub (sub (sub (p x.a y.a) (p x.b y.d)) (p x.c y.c)) (p x.d y.b),
   sub (sub (add (p x.a y.b) (p x.b y.a)) (p x.c y.d)) (p x.d y.c),
   sub (add (add (p x.a y.c) (p x.b y.b)) (p x.c y.a)) (p x.d y.d),
   add (add (add (p x.a y.d) (p x.b y.c)) (p x.c y.b)) (p x.d y.a)⟩

theorem SignedAmp.mul_value (x y : SignedAmp) : (x.mul y).value = x.value.mul y.value := by
  simp [SignedAmp.mul, SignedAmp.value, Amp.mul, signed_product_exact, Coeff.value_add, Coeff.value_subtract]

theorem amp_product_exact (x y : Amp) : ((SignedAmp.pack x).mul (SignedAmp.pack y)).value = x.mul y := by
  rw [SignedAmp.mul_value, SignedAmp.value_pack, SignedAmp.value_pack]

def SignedAmp.lane (x : SignedAmp) (i : Fin 4) : Coeff.Signed :=
  match i.val with
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | _ => x.d

theorem cavity_amp_product_read (x y : SignedAmp) (lane : Fin 4) (position : Nat)
    (entry : unified_cavity) :
    ∃ path : cavity_transition,
      let out := (path.fwd entry).particle
      out.w0.toNat + 2 ^ 32 * out.w1.toNat = (Coeff.word ((x.mul y).lane lane) position).toNat ∧
        path.rev (path.fwd entry) = entry ∧
        path.fwd (path.rev entry) = entry ∧
        (cavity_confined entry → cavity_confined (path.fwd entry)) := by
  simpa only [Coeff.swap_reads] using
    Coeff.cavity_swapped_word (Coeff.pack 0) ((x.mul y).lane lane) position entry

theorem low_half_word (x : UInt64) : x &&& 4294967295 = x % 4294967296 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt64.toNat_mod]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

theorem high_half_word (x : UInt64) : (x >>> 32) &&& 4294967295 = x / 4294967296 := by
  rw [low_half_word]
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, UInt64.toNat_shiftRight, UInt64.toNat_div]
  change (x.toNat >>> 32) % half = x.toNat / half
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul half_positive).mpr (base_split.symm ▸ x.toNat_lt))

/-- adding a word emits exactly the carry used by the native unsigned comparison. -/
def carry_word (a b : UInt64) : Nat := if a + b < a then 1 else 0

theorem carry_word_exact (a b : UInt64) :
    (a + b).toNat + base * carry_word a b = a.toNat + b.toNat := by
  simpa [Coeff.add_word, Coeff.bit_value, carry_word] using (Coeff.add_word_exact a b false)

def add_column (column : UInt64 × Nat) (w : UInt64) : UInt64 × Nat :=
  (column.1 + w, column.2 + carry_word column.1 w)

def column_value (column : UInt64 × Nat) : Nat := column.1.toNat + base * column.2

theorem add_column_exact (column : UInt64 × Nat) (w : UInt64) :
    column_value (add_column column w) = column_value column + w.toNat := by
  have local_add := carry_word_exact column.1 w
  simp only [add_column, column_value]
  grind

private theorem carry_max (a b : UInt64) : carry_word a b ≤ 1 := by
  unfold carry_word
  split <;> omega

private def first_column (p q r : UInt64 × UInt64) : UInt64 × Nat :=
  add_column (add_column (p.2, 0) q.1) r.1

private def second_column (q r s : UInt64 × UInt64) (carry : Nat) : UInt64 × Nat :=
  add_column (add_column (add_column (q.2, 0) r.2) s.1) (UInt64.ofNat carry)

private theorem first_count_bound (p q r : UInt64 × UInt64) : (first_column p q r).2 < base := by
  have h1 := carry_max p.2 q.1
  have h2 := carry_max (p.2 + q.1) r.1
  change 0 + carry_word p.2 q.1 + carry_word (p.2 + q.1) r.1 < 18446744073709551616
  omega

private theorem second_count_bound (q r s : UInt64 × UInt64) (carry : Nat) :
    (second_column q r s carry).2 < base := by
  have h1 := carry_max q.2 r.2
  have h2 := carry_max (q.2 + r.2) s.1
  have h3 := carry_max (q.2 + r.2 + s.1) (UInt64.ofNat carry)
  change 0 + carry_word q.2 r.2 + carry_word (q.2 + r.2) s.1 +
    carry_word (q.2 + r.2 + s.1) (UInt64.ofNat carry) < 18446744073709551616
  omega

def two_limb_product (a0 a1 b0 b1 : UInt64) : List UInt64 :=
  let p := word_product a0 b0
  let q := word_product a0 b1
  let r := word_product a1 b0
  let s := word_product a1 b1
  let c1 := first_column p q r
  let c2 := second_column q r s c1.2
  [p.1, c1.1, c2.1, s.2 + UInt64.ofNat c2.2]

theorem two_limb_exact (a0 a1 b0 b1 : UInt64) :
    word_value (two_limb_product a0 a1 b0 b1) = word_value [a0, a1] * word_value [b0, b1] := by
  let p := word_product a0 b0
  let q := word_product a0 b1
  let r := word_product a1 b0
  let s := word_product a1 b1
  let c1 := first_column p q r
  let c2 := second_column q r s c1.2
  have p_exact : p.1.toNat + base * p.2.toNat = a0.toNat * b0.toNat := word_product_exact _ _
  have q_exact : q.1.toNat + base * q.2.toNat = a0.toNat * b1.toNat := word_product_exact _ _
  have r_exact : r.1.toNat + base * r.2.toNat = a1.toNat * b0.toNat := word_product_exact _ _
  have s_exact : s.1.toNat + base * s.2.toNat = a1.toNat * b1.toNat := word_product_exact _ _
  have c1_exact : c1.1.toNat + base * c1.2 = p.2.toNat + q.1.toNat + r.1.toNat := by
    change column_value (first_column p q r) = _
    unfold first_column
    rw [add_column_exact, add_column_exact]
    simp [column_value]
  have c2_exact : c2.1.toNat + base * c2.2 = q.2.toNat + r.2.toNat + s.1.toNat + c1.2 := by
    change column_value (second_column q r s c1.2) = _
    unfold second_column
    rw [add_column_exact, add_column_exact, add_column_exact,
      UInt64.toNat_ofNat_of_lt' (first_count_bound p q r)]
    simp [column_value, c1]
  have product_exact : p.1.toNat + base * c1.1.toNat + base ^ 2 * c2.1.toNat +
      base ^ 3 * (s.2.toNat + c2.2) = (a0.toNat + base * a1.toNat) * (b0.toNat + base * b1.toNat) := by
    calc
      _ = p.1.toNat + base * (c1.1.toNat + base * c1.2) +
          base ^ 2 * (c2.1.toNat + base * c2.2) + base ^ 3 * s.2.toNat - base ^ 2 * c1.2 := by
        have cross : p.1.toNat + base * c1.1.toNat + base ^ 2 * c2.1.toNat +
            base ^ 3 * (s.2.toNat + c2.2) + base ^ 2 * c1.2 =
          p.1.toNat + base * (c1.1.toNat + base * c1.2) +
            base ^ 2 * (c2.1.toNat + base * c2.2) + base ^ 3 * s.2.toNat := by grind
        rw [← cross, Nat.add_sub_cancel]
      _ = (p.1.toNat + base * p.2.toNat) + base * (q.1.toNat + base * q.2.toNat) +
          base * (r.1.toNat + base * r.2.toNat) + base ^ 2 * (s.1.toNat + base * s.2.toNat) := by
        rw [c1_exact, c2_exact]
        generalize h : (p.1.toNat + base * p.2.toNat) + base * (q.1.toNat + base * q.2.toNat) +
          base * (r.1.toNat + base * r.2.toNat) + base ^ 2 * (s.1.toNat + base * s.2.toNat) = total
        have order : p.1.toNat + base * (p.2.toNat + q.1.toNat + r.1.toNat) +
            base ^ 2 * (q.2.toNat + r.2.toNat + s.1.toNat + c1.2) + base ^ 3 * s.2.toNat =
          total + base ^ 2 * c1.2 := by rw [← h]; grind
        rw [order, Nat.add_sub_cancel]
      _ = _ := by rw [p_exact, q_exact, r_exact, s_exact]; grind
  have a_bound : a0.toNat + base * a1.toNat < base ^ 2 := by
    have first := a0.toNat_lt
    have second := a1.toNat_lt
    change a0.toNat + 18446744073709551616 * a1.toNat < 18446744073709551616 ^ 2
    omega
  have b_bound : b0.toNat + base * b1.toNat < base ^ 2 := by
    have first := b0.toNat_lt
    have second := b1.toNat_lt
    change b0.toNat + 18446744073709551616 * b1.toNat < 18446744073709551616 ^ 2
    omega
  have output_bound := Nat.mul_lt_mul_of_lt_of_le a_bound (Nat.le_of_lt b_bound) (Nat.pow_pos base_positive)
  have top_bound : s.2.toNat + c2.2 < base := by
    have bound : base ^ 3 * (s.2.toNat + c2.2) < base ^ 3 * base := by
      rw [show base ^ 3 * base = base ^ 2 * base ^ 2 by grind]
      rw [← product_exact] at output_bound
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) output_bound
    exact Nat.lt_of_mul_lt_mul_left bound
  change p.1.toNat + base * (c1.1.toNat + base * (c2.1.toNat +
    base * ((s.2 + UInt64.ofNat c2.2).toNat + base * 0))) =
    (a0.toNat + base * (a1.toNat + base * 0)) * (b0.toNat + base * (b1.toNat + base * 0))
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (second_count_bound q r s c1.2)]
  change p.1.toNat + base * (c1.1.toNat + base * (c2.1.toNat +
    base * ((s.2.toNat + c2.2) % base + base * 0))) =
    (a0.toNat + base * (a1.toNat + base * 0)) * (b0.toNat + base * (b1.toNat + base * 0))
  rw [Nat.mod_eq_of_lt top_bound]
  grind

/-- the native shape is the length of the highest nonzero prefix. -/
def trim_product (d0 d1 d2 d3 : UInt64) : List UInt64 :=
  if d3 ≠ 0 then [d0, d1, d2, d3]
  else if d2 ≠ 0 then [d0, d1, d2]
  else if d1 ≠ 0 then [d0, d1]
  else if d0 ≠ 0 then [d0]
  else []

theorem trim_product_value (d0 d1 d2 d3 : UInt64) :
    word_value (trim_product d0 d1 d2 d3) = word_value [d0, d1, d2, d3] := by
  unfold trim_product
  split
  · rfl
  · rename_i h3
    have zero3 : d3 = 0 := by simpa using h3
    subst d3
    split
    · simp [word_value, decode]
    · rename_i h2
      have zero2 : d2 = 0 := by simpa using h2
      subst d2
      split
      · simp [word_value, decode]
      · rename_i h1
        have zero1 : d1 = 0 := by simpa using h1
        subst d1
        split
        · simp [word_value, decode]
        · rename_i h0
          have zero0 : d0 = 0 := by simpa using h0
          subst d0
          simp [word_value, decode]

theorem trim_product_normalized (d0 d1 d2 d3 : UInt64) :
    normalized ((trim_product d0 d1 d2 d3).map UInt64.toNat) := by
  have positive (d : UInt64) (nonzero : d ≠ 0) : 0 < d.toNat :=
    Nat.pos_of_ne_zero (fun zero => nonzero (UInt64.toNat.inj zero))
  refine ⟨?_, ?_⟩
  · intro word member
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp member
    exact d.toNat_lt
  · unfold trim_product
    split <;> rename_i nonzero
    · simpa using positive d3 nonzero
    · split <;> rename_i nonzero
      · simpa using positive d2 nonzero
      · split <;> rename_i nonzero
        · simpa using positive d1 nonzero
        · split <;> rename_i nonzero
          · simpa using positive d0 nonzero
          · decide

/-- w times w cubed is minus one even when the signed lanes span two words. -/
def wide_basis_check : Bool :=
  let left := (base - 1) + base * (base - 2)
  let right : Nat := (2 ^ 63 + 19) + base * (2 ^ 63 + 17)
  let input := SignedAmp.pack ⟨0, -(left : Int), 0, 0⟩
  let other := SignedAmp.pack ⟨0, 0, 0, (right : Int)⟩
  let out := input.mul other
  decide (out.a.limbs = [9223372036854775789, 18446744073709551579, 0, 9223372036854775825]) &&
    !out.a.negative && decide (out.b.limbs = [] ∧ out.c.limbs = [] ∧ out.d.limbs = [])

#eval wide_basis_check

#print axioms product_parts_exact
#print axioms product_parts_bounds
#print axioms word_product_parts
#print axioms word_product_exact
#print axioms schoolbook_exact
#print axioms signed_product_exact
#print axioms amp_product_exact
#print axioms cavity_amp_product_read
#print axioms carry_word_exact
#print axioms low_half_word
#print axioms high_half_word
#print axioms two_limb_exact
#print axioms trim_product_value
#print axioms trim_product_normalized

end Glean.Quantum.WideProduct
