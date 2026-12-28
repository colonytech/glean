import cavity_core
namespace glean.addresses
open leanonme.cavity_core

def upper (w : Int) := w / 1024
def lower (w : Int) := (w % 1024) * 4
def distance (pc target : Int) := upper target - upper pc
def signed (n : Int) := if n ≥ 1048576 then n - 2097152 else n
def recover (base pc target : Int) :=
  base + (upper pc + signed (distance pc target % 2097152)) * 4096 + lower target

theorem representable {pc target : Int} (p : 0 ≤ pc) (q : 0 ≤ target)
    (r : 4*pc < 4294967296) (s : 4*target < 4294967296) :
    -1048576 ≤ distance pc target ∧ distance pc target < 1048576 := by
  unfold distance upper
  omega

theorem exact (base pc target : Int)
    (h : -1048576 ≤ distance pc target ∧ distance pc target < 1048576) :
    recover base pc target = base + 4 * target := by
  unfold recover signed distance upper lower
  unfold distance upper at h
  split <;> omega

theorem addend (target : Int) : 0 ≤ lower target ∧ lower target < 4096 := by
  unfold lower
  omega

theorem fields (offset : Int) :
    offset % 2097152 % 4 + 4 * (offset % 2097152 / 4) = offset % 2097152 := by
  omega

theorem stack (n stride : Nat) (f : n*512 < stride) (i : Nat) (k : i ≤ n) :
    i*512 < stride := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 512 k) f

theorem words (n : Nat) : n % 65536 + 65536 * (n / 65536) = n := by omega

theorem relocation (lane i before after : Int) (a : 0 < before) (b : 0 ≤ i)
    (c : i < before) :
    lane * before + i + (lane * before + i) / before * (after - before) = lane * after + i := by
  rw [Int.add_comm (lane * before) i, Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt b c, Int.zero_add, Int.mul_sub]
  omega

theorem quoted (i n : Nat) (a : n ≥ 4) : (i+2)+(n-4)+2 = i+n := by omega

def observe (expected actual : Int) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ 0 (actual-expected) 0

theorem observed (s : unified_cavity) (h : cavity_confined s) (expected actual : Int) :
    let t := observe expected actual
    ((t.fwd s).signed_phase = s.signed_phase ↔ actual = expected) ∧
    cavity_confined (t.fwd s) ∧ t.rev (t.fwd s) = s := by
  intro t
  refine ⟨?_, t.h_preserves_confinement s h, t.h_left_inv s⟩
  change s.signed_phase + (actual - expected) = s.signed_phase ↔ _
  omega

#print axioms representable
#print axioms exact
#print axioms addend
#print axioms fields
#print axioms stack
#print axioms words
#print axioms relocation
#print axioms quoted
#print axioms observed
end glean.addresses
