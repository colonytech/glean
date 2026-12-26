import quantum_coeff

namespace Glean.Quantum.Coeff

open NatLimbs leanonme.cavity_core

def division_unit : Nat := 4294967296
def division_word : UInt64 := UInt64.ofNat division_unit

theorem division_unit_positive : 0 < division_unit := by decide
theorem division_unit_square : division_unit * division_unit = base := rfl
theorem division_word_value : division_word.toNat = division_unit := by decide

/-- one half-word division after an already reduced remainder. -/
def divide_half (divisor incoming digit : UInt64) : UInt64 × UInt64 :=
  let joined := incoming * division_word + digit
  (joined / divisor, joined % divisor)

theorem half_exact (divisor incoming digit : UInt64) (positive : 0 < divisor.toNat)
    (small : divisor.toNat ≤ division_unit) (below : incoming.toNat < divisor.toNat)
    (fits : digit.toNat < division_unit) :
    let answer := divide_half divisor incoming digit
    answer.1.toNat < division_unit ∧ answer.2.toNat < divisor.toNat ∧
      answer.1.toNat * divisor.toNat + answer.2.toNat =
        incoming.toNat * division_unit + digit.toNat := by
  have limit := Nat.mul_le_mul_right division_unit below
  change (incoming.toNat + 1) * division_unit ≤ divisor.toNat * division_unit at limit
  rw [Nat.add_mul, Nat.one_mul] at limit
  have packed_lt : incoming.toNat * division_unit + digit.toNat < divisor.toNat * division_unit := by omega
  have divisor_lt := Nat.mul_le_mul_right division_unit small
  rw [division_unit_square] at divisor_lt
  have packed_fits := Nat.lt_of_lt_of_le packed_lt divisor_lt
  have product_fits := Nat.lt_of_le_of_lt (Nat.le_add_right (incoming.toNat * division_unit) digit.toNat) packed_fits
  have pack : (incoming * division_word + digit).toNat =
      incoming.toNat * division_unit + digit.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, division_word_value]
    rw [Nat.mod_eq_of_lt (show incoming.toNat * division_unit < 2 ^ 64 from product_fits),
      Nat.mod_eq_of_lt (show incoming.toNat * division_unit + digit.toNat < 2 ^ 64 from packed_fits)]
  simp only [divide_half, UInt64.toNat_div, UInt64.toNat_mod, pack]
  refine ⟨(Nat.div_lt_iff_lt_mul positive).mpr ?_, Nat.mod_lt _ positive, ?_⟩
  · simpa only [Nat.mul_comm divisor.toNat division_unit] using packed_lt
  · rw [Nat.mul_comm _ divisor.toNat, Nat.add_comm]
    exact Nat.mod_add_div _ _

/-- a full machine limb divided without a wider register. -/
def divides_word (divisor incoming digit : UInt64) : UInt64 × UInt64 :=
  let high := divide_half divisor incoming (digit / division_word)
  let low := divide_half divisor high.2 (digit % division_word)
  (high.1 * division_word + low.1, low.2)

private theorem join_exact (r h l d hi ri lo rr u : Nat)
    (high : hi * d + ri = r * u + h) (low : lo * d + rr = ri * u + l) :
    (hi * u + lo) * d + rr = r * (u * u) + (h * u + l) := by
  calc
    _ = (hi * d) * u + (lo * d + rr) := by rw [Nat.add_mul]; ac_rfl
    _ = (hi * d + ri) * u + l := by rw [low, Nat.add_mul, Nat.add_assoc]
    _ = _ := by rw [high, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem divides_word_exact (divisor incoming digit : UInt64) (positive : 0 < divisor.toNat)
    (small : divisor.toNat ≤ division_unit) (below : incoming.toNat < divisor.toNat) :
    let output := divides_word divisor incoming digit
    output.1.toNat * divisor.toNat + output.2.toNat = incoming.toNat * base + digit.toNat ∧
      output.2.toNat < divisor.toNat := by
  simp only [divides_word]
  let high := divide_half divisor incoming (digit / division_word)
  let low := divide_half divisor high.2 (digit % division_word)
  have high_value : (digit / division_word).toNat = digit.toNat / division_unit := by
    rw [UInt64.toNat_div, division_word_value]
  have low_value : (digit % division_word).toNat = digit.toNat % division_unit := by
    rw [UInt64.toNat_mod, division_word_value]
  have high_bound : (digit / division_word).toNat < division_unit := by
    rw [high_value]
    apply (Nat.div_lt_iff_lt_mul division_unit_positive).mpr
    rw [division_unit_square]
    exact digit.toNat_lt
  have low_bound : (digit % division_word).toNat < division_unit := by
    rw [low_value]
    exact Nat.mod_lt _ division_unit_positive
  obtain ⟨qhi, remhi, eqhi⟩ := half_exact divisor incoming (digit / division_word) positive small below high_bound
  obtain ⟨qlo, remlo, eqlo⟩ := half_exact divisor high.2 (digit % division_word) positive small remhi low_bound
  change high.1.toNat < division_unit at qhi
  change low.1.toNat < division_unit at qlo
  change high.1.toNat * divisor.toNat + high.2.toNat = incoming.toNat * division_unit + (digit / division_word).toNat at eqhi
  change low.1.toNat * divisor.toNat + low.2.toNat = high.2.toNat * division_unit + (digit % division_word).toNat at eqlo
  have limit := Nat.mul_le_mul_right division_unit qhi
  change (high.1.toNat + 1) * division_unit ≤ division_unit * division_unit at limit
  rw [Nat.add_mul, Nat.one_mul, division_unit_square] at limit
  have qbound : high.1.toNat * division_unit + low.1.toNat < base :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left qlo _) limit
  have qhigh := Nat.lt_of_le_of_lt (Nat.le_add_right (high.1.toNat * division_unit) low.1.toNat) qbound
  have exact_join : (high.1 * division_word + low.1).toNat =
      high.1.toNat * division_unit + low.1.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, division_word_value]
    rw [Nat.mod_eq_of_lt (show high.1.toNat * division_unit < 2 ^ 64 from qhigh),
      Nat.mod_eq_of_lt (show high.1.toNat * division_unit + low.1.toNat < 2 ^ 64 from qbound)]
  refine ⟨?_, remlo⟩
  have digit_eq : (digit / division_word).toNat * division_unit +
      (digit % division_word).toNat = digit.toNat := by
    rw [high_value, low_value, Nat.mul_comm (digit.toNat / division_unit) division_unit, Nat.add_comm]
    exact Nat.mod_add_div _ _
  calc
    _ = (high.1.toNat * division_unit + low.1.toNat) * divisor.toNat + low.2.toNat := by rw [exact_join]
    _ = incoming.toNat * (division_unit * division_unit) +
        ((digit / division_word).toNat * division_unit + (digit % division_word).toNat) :=
      join_exact _ _ _ _ _ _ _ _ _ eqhi eqlo
    _ = _ := by rw [division_unit_square, digit_eq]

/-- a stream presents the most significant limb first. -/
def division_input (words : Nat → UInt64) : Nat → Nat
  | 0 => 0
  | n + 1 => division_input words n * base + (words n).toNat

def division_scan (words : Nat → UInt64) (divisor : UInt64) : Nat → Nat × UInt64
  | 0 => (0, 0)
  | n + 1 =>
    let prior := division_scan words divisor n
    let next := divides_word divisor prior.2 (words n)
    (prior.1 * base + next.1.toNat, next.2)

theorem division_scan_decomposes (words : Nat → UInt64) (divisor : UInt64)
    (positive : 0 < divisor.toNat) (small : divisor.toNat ≤ division_unit) (width : Nat) :
    let result := division_scan words divisor width
    result.1 * divisor.toNat + result.2.toNat = division_input words width ∧
      result.2.toNat < divisor.toNat := by
  induction width with
  | zero => simpa [division_scan, division_input] using positive
  | succ n ih =>
    let prior := division_scan words divisor n
    let next := divides_word divisor prior.2 (words n)
    change prior.1 * divisor.toNat + prior.2.toNat = division_input words n ∧
      prior.2.toNat < divisor.toNat at ih
    have step := divides_word_exact divisor prior.2 (words n) positive small ih.2
    change (prior.1 * base + next.1.toNat) * divisor.toNat + next.2.toNat =
        division_input words n * base + (words n).toNat ∧ next.2.toNat < divisor.toNat
    refine ⟨?_, step.2⟩
    calc
      _ = (prior.1 * divisor.toNat) * base + (next.1.toNat * divisor.toNat + next.2.toNat) := by
        rw [Nat.add_mul]
        ac_rfl
      _ = (prior.1 * divisor.toNat + prior.2.toNat) * base + (words n).toNat := by
        rw [step.1, Nat.add_mul, Nat.add_assoc]
      _ = _ := by rw [ih.1]

theorem division_scan_exact (words : Nat → UInt64) (divisor : UInt64)
    (positive : 0 < divisor.toNat) (small : divisor.toNat ≤ division_unit) (width : Nat) :
    let result := division_scan words divisor width
    result.1 = division_input words width / divisor.toNat ∧
      result.2.toNat = division_input words width % divisor.toNat := by
  have ⟨identity, bound⟩ := division_scan_decomposes words divisor positive small width
  let result := division_scan words divisor width
  change result.1 * divisor.toNat + result.2.toNat = division_input words width at identity
  change result.2.toNat < divisor.toNat at bound
  change result.1 = division_input words width / divisor.toNat ∧
    result.2.toNat = division_input words width % divisor.toNat
  rw [← identity, Nat.mul_comm result.1 divisor.toNat, Nat.add_comm]
  rw [Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt bound, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]
  exact ⟨rfl, rfl⟩

private theorem division_input_agrees (left right : Nat → UInt64) (width : Nat)
    (agree : ∀ i, i < width → left i = right i) :
    division_input left width = division_input right width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    rw [division_input, division_input, agree n (Nat.lt_succ_self n)]
    rw [ih (fun i hi => agree i (Nat.lt_trans hi (Nat.lt_succ_self n)))]

private theorem prefix_shift (digits : Nat → UInt64) (width : Nat) :
    prefix_value digits (width + 1) =
      (digits 0).toNat + base * prefix_value (fun i => digits (i + 1)) width := by
  induction width with
  | zero => simp [prefix_value]
  | succ n ih =>
    rw [prefix_value, ih, prefix_value]
    simp only [Nat.pow_succ, Nat.mul_add]
    ac_rfl

theorem division_input_little_endian (digits : Nat → UInt64) (width : Nat) :
    division_input (fun position => digits (width - 1 - position)) width =
      prefix_value digits width := by
  induction width generalizing digits with
  | zero => rfl
  | succ n ih =>
    have first :
        division_input (fun position => digits (n + 1 - 1 - position)) n =
          division_input (fun position => digits ((n - 1 - position) + 1)) n :=
      division_input_agrees _ _ _ (fun i inside => congrArg digits (by omega))
    have last : n + 1 - 1 - n = 0 := by omega
    rw [division_input, first, ih (fun i => digits (i + 1)), last, prefix_shift]
    ac_rfl

theorem division_input_encoded (value width : Nat) (fits : value < base ^ width) :
    division_input (fun position => read (encode value) (width - 1 - position)) width = value := by
  rw [division_input_little_endian, prefix_encoded, Nat.mod_eq_of_lt fits]

theorem native_descending_index (width position : UInt64) (inside : position.toNat < width.toNat) :
    (width - 1 - position).toNat = width.toNat - 1 - position.toNat := by
  have one : (1 : UInt64) ≤ width := UInt64.le_iff_toNat_le.mpr (by
    change 1 ≤ width.toNat
    omega)
  have prior : (width - 1).toNat = width.toNat - 1 := UInt64.toNat_sub_of_le _ _ one
  have fits : position ≤ width - 1 := UInt64.le_iff_toNat_le.mpr (by rw [prior]; omega)
  rw [UInt64.toNat_sub_of_le _ _ fits, prior]

theorem rational_numerator_quotient (source : Fraction) (words : Nat → UInt64) (divisor : UInt64)
    (width : Nat) (input_exact : division_input words width = decode source.numerator.limbs)
    (factor : divisor.toNat = (reduce source).factor) (small : divisor.toNat ≤ division_unit) :
    let result := division_scan words divisor width
    result.1 = decode (reduce source).fraction.numerator.limbs ∧ result.2.toNat = 0 := by
  have positive : 0 < divisor.toNat := by
    rw [factor]
    exact (reduce source).factor_positive
  have ⟨q, r⟩ := division_scan_exact words divisor positive small width
  change (division_scan words divisor width).1 = _ ∧ (division_scan words divisor width).2.toNat = 0
  rw [q, r, input_exact, factor]
  exact ⟨(decode_encode _).symm, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left ..)⟩

theorem rational_denominator_quotient (source : Fraction) (words : Nat → UInt64) (divisor : UInt64)
    (width : Nat) (input_exact : division_input words width = source.denominator)
    (factor : divisor.toNat = (reduce source).factor) (small : divisor.toNat ≤ division_unit) :
    let result := division_scan words divisor width
    result.1 = (reduce source).fraction.denominator ∧ result.2.toNat = 0 := by
  have positive : 0 < divisor.toNat := by
    rw [factor]
    exact (reduce source).factor_positive
  have ⟨q, r⟩ := division_scan_exact words divisor positive small width
  change (division_scan words divisor width).1 = _ ∧ (division_scan words divisor width).2.toNat = 0
  rw [q, r, input_exact, factor]
  exact ⟨rfl, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)⟩

theorem cavity_quotient_read (words : Nat → UInt64) (divisor : UInt64) (width index : Nat)
    (entry : unified_cavity) :
    let quotient := (division_scan words divisor width).1
    let word := NatLimbs.read (encode quotient) index
    let path := Glean.move entry.particle
      ⟨UInt32.ofNat word.toNat, UInt32.ofNat (word.toNat / 2 ^ 32), 0, 0⟩
    let output := path.fwd entry
    output.particle.w0.toNat + 2 ^ 32 * output.particle.w1.toNat =
      quotient / base ^ index % base ∧
      path.rev output = entry ∧ (cavity_confined entry → cavity_confined output) :=
  cavity_limb_read (division_scan words divisor width).1 index entry

#print axioms half_exact
#print axioms divides_word_exact
#print axioms division_scan_decomposes
#print axioms division_scan_exact
#print axioms division_input_encoded
#print axioms native_descending_index
#print axioms rational_numerator_quotient
#print axioms rational_denominator_quotient
#print axioms cavity_quotient_read

end Glean.Quantum.Coeff
