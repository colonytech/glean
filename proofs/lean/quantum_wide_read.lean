import quantum_read
import quantum_ring

/- exact amplitude readout from the signed limbs. one frame is four 32 bit
   cells on the existing light port. the stream order is digit, then lane. -/
namespace Glean.Quantum.WideRead
open leanonme.cavity_core
open NatLimbs

abbrev Lane := Fin 5
abbrev Values := Lane → Int

def fields (a : Amp) (weight : Int) : Values :=
  fun i => match i.val with
    | 0 => a.a | 1 => a.b | 2 => a.c | 3 => a.d | _ => weight

def source (w : World) (arity address : Nat) : Values :=
  fields (w.reads arity address) w.weight

structure Frame where
  lo : UInt32
  hi : UInt32
  lane : UInt32
  tag : UInt32
  deriving Repr, DecidableEq

def frame (s : Coeff.Signed) (lane : Lane) (i : Nat) : Frame :=
  let d := (Coeff.word s i).toNat
  ⟨UInt32.ofNat d, UInt32.ofNat (d / 2 ^ 32), UInt32.ofNat lane.val,
    if i < s.limbs.length then (if s.negative then 2 else 1) else 0⟩

def join (f : Frame) : UInt64 :=
  UInt64.ofNat (f.lo.toNat + 2 ^ 32 * f.hi.toNat)

theorem digit_exact (s : Coeff.Signed) (lane : Lane) (i : Nat) :
    join (frame s lane i) = Coeff.word s i := by
  let d := (Coeff.word s i).toNat
  have bound : d < 18446744073709551616 := (Coeff.word s i).toFin.isLt
  have pair : d % 4294967296 + 4294967296 * (d / 4294967296 % 4294967296) = d := by omega
  apply UInt64.toNat_inj.mp
  simp only [join, frame, UInt32.toNat_ofNat', UInt64.toNat_ofNat']
  change (d % 4294967296 + 4294967296 * (d / 4294967296 % 4294967296)) % 18446744073709551616 = d
  rw [pair, Nat.mod_eq_of_lt bound]

theorem padded (s : Coeff.Signed) (lane : Lane) (i : Nat) (h : s.limbs.length ≤ i) :
    frame s lane i = ⟨0, 0, UInt32.ofNat lane.val, 0⟩ := by
  unfold frame
  rw [Coeff.missing_word s i h, ite_eq_right (Nat.not_lt.mpr h)]
  rfl

private theorem fits (ds : List Nat) (h : ∀ d ∈ ds, d < base) :
    decode ds < base ^ ds.length := by
  induction ds with
  | nil => simp [decode]
  | cons d tail ih =>
    have hd := h d (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons.mpr (.inr hx)))
    rw [decode, List.length_cons, Nat.pow_succ, Nat.mul_comm _ base]
    unfold base at *
    omega

def emit (v : Values) (i : Nat) (lane : Lane) : Frame :=
  frame (Coeff.pack (v lane)) lane i

def recover (width : Nat) (frames : Nat → Lane → Frame) : Values := fun lane =>
  let mag := Coeff.prefix_value (fun i => join (frames i lane)) width
  if width = 0 then 0 else if (frames 0 lane).tag = 2 then -(mag : Int) else mag

def Fits (width : Nat) (v : Values) : Prop :=
  ∀ lane, (Coeff.pack (v lane)).limbs.length ≤ width

theorem signed_exact (v : Values) (width : Nat) (room : Fits width v) :
    recover width (emit v) = v := by
  funext lane
  let s := Coeff.pack (v lane)
  have capacity : s.limbs.length ≤ width := room lane
  have mag : Coeff.prefix_value (fun i => join (emit v i lane)) width = decode s.limbs := by
    simp only [emit, digit_exact]
    have form : s.limbs = encode (decode s.limbs) := (encode_decode _ s.normalized).symm
    change Coeff.prefix_value (read s.limbs) width = decode s.limbs
    have lt := Nat.lt_of_lt_of_le (fits _ s.normalized.1)
      (Nat.pow_le_pow_right base_positive capacity)
    calc
      _ = Coeff.prefix_value (read (encode (decode s.limbs))) width := congrArg
        (fun l => Coeff.prefix_value (read l) width) form
      _ = _ := by rw [Coeff.prefix_encoded, Nat.mod_eq_of_lt lt]
  unfold recover
  rw [mag]
  have value : Coeff.value s = v lane := Coeff.value_pack _
  refine Eq.trans ?_ value
  change (if width = 0 then (0 : Int) else if (frame s lane 0).tag = 2 then
    -(decode s.limbs : Int) else decode s.limbs) = Coeff.value s
  by_cases e : s.limbs = []
  · simp [e, Coeff.value, decode]
  · have len : 0 < s.limbs.length := Nat.pos_of_ne_zero (fun h => e (List.length_eq_zero_iff.mp h))
    have pos : width ≠ 0 := by omega
    cases sign : s.negative <;> simp [pos, Coeff.value, frame, len, sign]

theorem low_word_compatible (w : World) (k c width : Nat) (room : Fits width (source w k c)) :
    (fun i => BitVec.ofInt 64 (recover width (emit (source w k c)) i)) =
      Readout.word w k c := by
  rw [signed_exact _ _ room]
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

abbrev Window (width : Nat) := Fin width → Lane → Frame

def take (width : Nat) (v : Values) : Window width :=
  fun i => emit v i.val

def extend {width : Nat} (w : Window width) (i : Nat) (lane : Lane) : Frame :=
  if h : i < width then w ⟨i, h⟩ lane else ⟨0,0,UInt32.ofNat lane.val,0⟩

theorem exact_window (v : Values) (width : Nat) (h : Fits width v) :
    recover width (extend (take width v)) = v := by
  have e : extend (take width v) = emit v := by
    funext i j
    unfold extend
    split
    · rfl
    · rename_i outside
      exact (padded _ _ i (Nat.le_trans (h j) (Nat.le_of_not_lt outside))).symm
  rw [e, signed_exact _ _ h]

def capacity (v : Values) : Nat :=
  let n := fun i => (Coeff.pack (v i)).limbs.length
  max 1 (max (max (n 0) (n 1)) (max (n 2) (max (n 3) (n 4))))

theorem fits_capacity (v : Values) : Fits (capacity v) v := by
  intro lane
  match lane with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
    simp [capacity] <;> omega

theorem complete_read (w : World) (arity address : Nat) :
    let v := source w arity address
    recover (capacity v) (extend (take (capacity v) v)) = v :=
  exact_window _ _ (fits_capacity _)

#print axioms exact_window
#print axioms fits_capacity
#print axioms complete_read
#print axioms digit_exact
#print axioms padded
#print axioms signed_exact
#print axioms low_word_compatible
end Glean.Quantum.WideRead
