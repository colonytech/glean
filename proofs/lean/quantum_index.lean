import model
import Init.Data.UInt.Lemmas

namespace Glean.Quantum.NatLimbs

/-! the exact natural values carried by little-endian address and counter limbs.
these are data conversion and arithmetic laws for the quantum model. -/

def base : Nat := 2 ^ 64

theorem base_positive : 0 < base := by decide
theorem base_multiple : 1 < base := by decide

def encode (value : Nat) : List Nat :=
  if _zero : value = 0 then [] else value % base :: encode (value / base)
termination_by value
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _zero) base_multiple

def decode : List Nat → Nat
  | [] => 0
  | limb :: tail => limb + base * decode tail

def normalized (limbs : List Nat) : Prop :=
  (∀ limb ∈ limbs, limb < base) ∧ 0 < limbs.getLast?.getD 1

@[simp] theorem encode_zero : encode 0 = [] := by rw [encode]; decide

theorem encode_positive (value : Nat) (positive : 0 < value) :
    encode value = value % base :: encode (value / base) := by
  rw [encode]
  simp only [Nat.ne_of_gt positive, dite_false]

theorem encode_nonempty {value : Nat} (positive : 0 < value) : encode value ≠ [] := by
  rw [encode_positive value positive]
  simp

theorem encode_nil_iff (value : Nat) : encode value = [] ↔ value = 0 := by
  constructor
  · intro empty
    by_cases zero : value = 0
    · exact zero
    · exact (encode_nonempty (Nat.pos_of_ne_zero zero) empty).elim
  · intro zero
    subst value
    exact encode_zero

theorem decode_encode (value : Nat) : decode (encode value) = value := by
  induction value using Nat.strongRecOn with
  | ind value ih =>
    by_cases zero : value = 0
    · subst value
      rw [encode_zero]
      rfl
    · have positive := Nat.pos_of_ne_zero zero
      rw [encode_positive value positive, decode, ih _ (Nat.div_lt_self positive base_multiple)]
      exact Nat.mod_add_div value base

theorem normalized_empty : normalized [] := by
  simp [normalized]

theorem normalized_single (limb : Nat) (positive : 0 < limb) (bound : limb < base) :
    normalized [limb] := by
  refine ⟨?_, positive⟩
  intro word member
  rw [List.mem_singleton.mp member]
  exact bound

theorem normalized_cons (limb : Nat) (tail : List Nat)
    (bound : limb < base) (nonempty : tail ≠ []) (known : normalized tail) : normalized (limb :: tail) := by
  refine ⟨?_, ?_⟩
  · intro word member
    rcases List.mem_cons.mp member with rfl | member
    · exact bound
    · exact known.1 word member
  · rw [List.getLast?_cons_of_ne_nil nonempty]
    exact known.2

theorem normalized_tail (limb : Nat) (tail : List Nat) (known : normalized (limb :: tail)) :
    normalized tail := by
  by_cases empty : tail = []
  · subst tail
    exact normalized_empty
  · refine ⟨fun word member => known.1 word (List.mem_cons.mpr (Or.inr member)), ?_⟩
    rw [← List.getLast?_cons_of_ne_nil (x := limb) empty]
    exact known.2

theorem encode_normalized (value : Nat) : normalized (encode value) := by
  induction value using Nat.strongRecOn with
  | ind value ih =>
    by_cases zero : value = 0
    · subst value
      rw [encode_zero]
      exact normalized_empty
    · have positive := Nat.pos_of_ne_zero zero
      rw [encode_positive value positive]
      by_cases quotient : value / base = 0
      · have small := (Nat.div_eq_zero_iff_lt base_positive).mp quotient
        rw [quotient, encode_zero, Nat.mod_eq_of_lt small]
        exact normalized_single value positive small
      · exact normalized_cons _ _ (Nat.mod_lt _ base_positive) (encode_nonempty (Nat.pos_of_ne_zero quotient))
          (ih _ (Nat.div_lt_self positive base_multiple))

theorem encode_limb_bound (value limb : Nat) (present : limb ∈ encode value) : limb < base :=
  (encode_normalized value).1 limb present

theorem encode_high_nonzero (value limb : Nat) (last : (encode value).getLast? = some limb) :
    0 < limb := by
  have bound := (encode_normalized value).2
  rw [last] at bound
  exact bound

theorem positive_decode (limbs : List Nat) (known : normalized limbs) (nonempty : limbs ≠ []) :
    0 < decode limbs := by
  induction limbs with
  | nil => exact (nonempty rfl).elim
  | cons limb tail ih =>
    by_cases empty : tail = []
    · subst tail
      have positive : 0 < limb := known.2
      simpa [decode] using positive
    · have positive := ih (normalized_tail limb tail known) empty
      have rest := Nat.mul_pos base_positive positive
      simp only [decode]
      omega

theorem encode_decode (limbs : List Nat) (known : normalized limbs) :
    encode (decode limbs) = limbs := by
  induction limbs with
  | nil => exact encode_zero
  | cons limb tail ih =>
    have limb_bound := known.1 limb (List.mem_cons.mpr (Or.inl rfl))
    have positive := positive_decode (limb :: tail) known (by simp)
    have low : decode (limb :: tail) % base = limb := by
      simp only [decode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt limb_bound]
    have high : decode (limb :: tail) / base = decode tail := by
      simp only [decode, Nat.add_mul_div_left _ _ base_positive,
        (Nat.div_eq_zero_iff_lt base_positive).mpr limb_bound, Nat.zero_add]
    rw [encode_positive _ positive, low, high, ih (normalized_tail limb tail known)]

theorem normalized_zero_iff (limbs : List Nat) (known : normalized limbs) :
    decode limbs = 0 ↔ limbs = [] := by
  constructor
  · intro zero
    have h := encode_decode limbs known
    rw [zero, encode_zero] at h
    exact h.symm
  · rintro rfl
    rfl

def as_words (limbs : List Nat) : List UInt64 := limbs.map UInt64.ofNat

theorem word_roundtrip (limbs : List Nat) (bound : ∀ limb ∈ limbs, limb < base) :
    (as_words limbs).map UInt64.toNat = limbs := by
  induction limbs with
  | nil => rfl
  | cons limb tail ih =>
    change (UInt64.ofNat limb).toNat :: (as_words tail).map UInt64.toNat = limb :: tail
    have limit : limb < 2 ^ 64 := bound limb (List.mem_cons.mpr (Or.inl rfl))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt limit]
    rw [ih (fun word member => bound word (List.mem_cons.mpr (Or.inr member)))]

theorem natural_word_roundtrip (value : Nat) :
    decode ((as_words (encode value)).map UInt64.toNat) = value := by
  rw [word_roundtrip _ (encode_normalized value).1, decode_encode]

/-- the carry stays in the subsequent limb and allocates one if necessary. -/
def increment : List Nat → List Nat
  | [] => [1]
  | limb :: tail => if limb + 1 < base then (limb + 1) :: tail else 0 :: increment tail

/-- borrow from the next limb, releasing the last limb when it reaches zero. -/
def decrement : List Nat → List Nat
  | [] => []
  | limb :: tail =>
    if limb = 0 then (base - 1) :: decrement tail
    else if limb = 1 ∧ tail = [] then []
    else (limb - 1) :: tail

private theorem increment_nonempty (limbs : List Nat) : increment limbs ≠ [] := by
  cases limbs with
  | nil => simp [increment]
  | cons limb tail =>
    rw [increment]
    split <;> simp

theorem increment_spec (limbs : List Nat) (known : normalized limbs) :
    normalized (increment limbs) ∧ decode (increment limbs) = decode limbs + 1 := by
  induction limbs with
  | nil =>
    exact ⟨normalized_single 1 (by decide) base_multiple, rfl⟩
  | cons limb tail ih =>
    have limit := known.1 limb (List.mem_cons.mpr (Or.inl rfl))
    have tail_known := normalized_tail limb tail known
    by_cases fits : limb + 1 < base
    · rw [increment, ite_eq_left fits]
      constructor
      · by_cases empty : tail = []
        · subst tail
          exact normalized_single _ (by omega) fits
        · exact normalized_cons _ _ fits empty tail_known
      · simp only [decode]
        omega
    · have full : limb + 1 = base := by omega
      obtain ⟨next_known, next_value⟩ := ih tail_known
      rw [increment, ite_eq_right fits]
      refine ⟨normalized_cons 0 _ base_positive (increment_nonempty tail) next_known, ?_⟩
      simp only [decode, next_value, Nat.zero_add, Nat.mul_add, Nat.mul_one]
      omega

theorem decrement_spec (limbs : List Nat) (known : normalized limbs) :
    normalized (decrement limbs) ∧ decode (decrement limbs) = decode limbs - 1 := by
  induction limbs with
  | nil => exact ⟨normalized_empty, rfl⟩
  | cons limb tail ih =>
    have limit := known.1 limb (List.mem_cons.mpr (Or.inl rfl))
    have tail_known := normalized_tail limb tail known
    by_cases borrow : limb = 0
    · subst limb
      have nonempty : tail ≠ [] := by
        intro empty
        subst tail
        have impossible : 0 < (0 : Nat) := known.2
        omega
      have tail_positive := positive_decode tail tail_known nonempty
      obtain ⟨next_known, next_value⟩ := ih tail_known
      have digit_positive := Nat.sub_pos_of_lt base_multiple
      have digit_bound : base - 1 < base := by omega
      rw [decrement, ite_eq_left rfl]
      constructor
      · by_cases released : decrement tail = []
        · rw [released]
          exact normalized_single _ digit_positive digit_bound
        · exact normalized_cons _ _ digit_bound released next_known
      · have restore : decode tail - 1 + 1 = decode tail := by omega
        have products : base * (decode tail - 1) + base = base * decode tail := by
          calc
            _ = base * (decode tail - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = base * decode tail := by rw [restore]
        simp only [decode, Nat.zero_add, next_value]
        omega
    · rw [decrement, ite_eq_right borrow]
      by_cases release : limb = 1 ∧ tail = []
      · rw [ite_eq_left release]
        rcases release with ⟨rfl, rfl⟩
        exact ⟨normalized_empty, rfl⟩
      · rw [ite_eq_right release]
        have fits : limb - 1 < base := by omega
        constructor
        · by_cases empty : tail = []
          · subst tail
            have more : limb ≠ 1 := fun same => release ⟨same, rfl⟩
            exact normalized_single _ (by omega) fits
          · exact normalized_cons _ _ fits empty tail_known
        · simp only [decode]
          omega

theorem increment_encode (value : Nat) : increment (encode value) = encode (value + 1) := by
  obtain ⟨known, meaning⟩ := increment_spec (encode value) (encode_normalized value)
  calc
    increment (encode value) = encode (decode (increment (encode value))) := (encode_decode _ known).symm
    _ = encode (value + 1) := by rw [meaning, decode_encode]

theorem decrement_encode (value : Nat) : decrement (encode value) = encode (value - 1) := by
  obtain ⟨known, meaning⟩ := decrement_spec (encode value) (encode_normalized value)
  calc
    decrement (encode value) = encode (decode (decrement (encode value))) := (encode_decode _ known).symm
    _ = encode (value - 1) := by rw [meaning, decode_encode]

theorem carry_borrow (value : Nat) : decrement (increment (encode value)) = encode value := by
  rw [increment_encode, decrement_encode, Nat.add_sub_cancel]

theorem borrow_carry (value : Nat) (positive : 0 < value) :
    increment (decrement (encode value)) = encode value := by
  have restored : value - 1 + 1 = value := by omega
  rw [decrement_encode, increment_encode, restored]

def read (limbs : List Nat) (index : Nat) : UInt64 :=
  UInt64.ofNat (limbs[index]?.getD 0)

theorem encode_digit (value index : Nat) :
    (encode value)[index]?.getD 0 = value / base ^ index % base := by
  induction index generalizing value with
  | zero =>
    by_cases zero : value = 0
    · subst value
      simp
    · rw [encode_positive value (Nat.pos_of_ne_zero zero)]
      simp
  | succ index ih =>
    by_cases zero : value = 0
    · subst value
      simp
    · rw [encode_positive value (Nat.pos_of_ne_zero zero), List.getElem?_cons_succ, ih]
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm base (base ^ index)]

theorem read_exact (limbs : List Nat) (index : Nat) (known : normalized limbs) :
    (read limbs index).toNat = limbs[index]?.getD 0 := by
  have limit : limbs[index]?.getD 0 < 2 ^ 64 := by
    cases found : limbs[index]? with
    | none => exact base_positive
    | some limb => exact known.1 limb (List.mem_of_getElem? found)
  unfold read
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt limit]

theorem read_encoded (value index : Nat) :
    (read (encode value) index).toNat = value / base ^ index % base := by
  rw [read_exact _ _ (encode_normalized value), encode_digit]

theorem rollover :
    let source := [base - 1]
    let carried := increment source
    let returned := decrement carried
    carried = [0, 1] ∧ returned = source ∧ decode source = base - 1 ∧
      decode carried = base ∧ decode returned = base - 1 ∧
      (read source 0).toNat = base - 1 ∧ (read source 1).toNat = 0 ∧
      (read carried 0).toNat = 0 ∧ (read carried 1).toNat = 1 ∧
      (read returned 0).toNat = base - 1 ∧ (read returned 1).toNat = 0 := by
  decide

#print axioms decode_encode
#print axioms encode_high_nonzero
#print axioms encode_decode
#print axioms natural_word_roundtrip
#print axioms carry_borrow
#print axioms borrow_carry
#print axioms read_encoded
#print axioms rollover

open leanonme.cavity_core

private def limb_carrier (word : UInt64) : Glean.Address :=
  ⟨UInt32.ofNat word.toNat, UInt32.ofNat (word.toNat / 2 ^ 32), 0, 0⟩

private def limb_value (particle : Glean.Address) : Nat :=
  particle.w0.toNat + 2 ^ 32 * particle.w1.toNat

private theorem limb_carrier_value (word : UInt64) :
    limb_value (limb_carrier word) = word.toNat := by
  have bound : word.toNat < 18446744073709551616 := word.toFin.isLt
  unfold limb_value limb_carrier
  simp only [UInt32.toNat_ofNat']
  change word.toNat % 4294967296 + 4294967296 *
    (word.toNat / 4294967296 % 4294967296) = word.toNat
  omega

theorem cavity_limb_read (value index : Nat) (entry : unified_cavity) :
    let path := Glean.move entry.particle (limb_carrier (read (encode value) index))
    limb_value (path.fwd entry).particle = value / base ^ index % base ∧
      path.rev (path.fwd entry) = entry ∧
      (cavity_confined entry → cavity_confined (path.fwd entry)) := by
  dsimp only
  constructor
  · rw [Glean.follow, limb_carrier_value, read_encoded]
  · exact ⟨(Glean.move _ _).h_left_inv entry, (Glean.move _ _).h_preserves_confinement entry⟩

#print axioms cavity_limb_read

end Glean.Quantum.NatLimbs
