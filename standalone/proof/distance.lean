import cavity_core

/-!
native targets are word indices relative to the start of the virtual
machine. short branches use a signed displacement. a long transfer
materializes its target and adds the common base without masking the
difference. only the enclosing image determines the width of a target.
-/
namespace glean.distance

open leanonme.cavity_core

def short (site dest : Nat) :=
  if site ≤ dest then dest - site else 67108864 - (site - dest)

def decode (site bits : Nat) : Int :=
  site + (bits : Int) - if bits < 33554432 then 0 else 67108864

theorem reachable (site dest size : Nat) (hs : site < size) (hd : dest < size)
    (hw : size ≤ 33554432) :
    short site dest < 67108864 ∧ decode site (short site dest) = dest := by
  unfold decode short
  split <;> split <;> omega

theorem wrap_is_wrong (site : Nat) :
    decode site (short site (site+33554432)) ≠ site+33554432 := by
  unfold decode short
  split <;> split <;> omega

def target (d : Nat) := d % 65536 + 65536 * (d / 65536)
theorem materialize (d : Nat) : target d = d := by unfold target; omega

theorem fields (d : Nat) (h : d < 4294967296) :
    d % 65536 < 65536 ∧ d / 65536 < 65536 := by omega

def transfer (site dest : Nat) : cavity_transition :=
  coupled_cavity_transition ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ 0
    (4 * ((target dest : Int) - site)) 0

theorem arrives (site dest : Nat) (base : Int) (s : unified_cavity)
    (h : cavity_confined s) (at_site : s.signed_phase = base + 4 * site) :
    let t := transfer site dest
    (t.fwd s).signed_phase = base + 4 * dest ∧ cavity_confined (t.fwd s) ∧
    (t.fwd s).exterior_history_bytes = 0 ∧ t.rev (t.fwd s) = s ∧
    t.fwd (t.rev s) = s := by
  intro t
  have hc := t.h_preserves_confinement s h
  refine ⟨?_, hc, hc.2.2, t.h_left_inv s, t.h_right_inv s⟩
  change s.signed_phase + 4 * ((target dest : Int) - site) = _
  rw [materialize]
  omega

def node (base i : Nat) (wide : Bool) :=
  base + (i - 1) * (if wide then 4 else 2)

theorem ends (base i : Nat) (hi : 0 < i) :
    node base i true + 3 + 1 = base + 4*i ∧
    node base i false + 1 + 1 = base + 2*i := by
  simp [node]
  omega

-- in long blocks the conditional skips a five-word transfer. both
-- statement paths include a pair of argument words, a pair of direction
-- words, and a five-word call. a reversed let also has a three-word pop.
def forward (base j : Nat) := base + 13 + j * 9
def bindings (base n : Nat) := forward base n + 5
def reverse (base n l : Nat) := bindings base n + l * 9
def finish (base n l : Nat) := reverse base n l + n * 9 - l * 6

theorem emission (base n l : Nat) (h : l ≤ n) :
    base + 7 + 6 = forward base 0 ∧
    bindings base n = forward base n + 5 ∧
    reverse base n l + ((n-l) * 9 + l * 3) = finish base n l ∧
    finish base n l + 7 = base + 25 + n * 18 + l * 3 := by
  unfold finish reverse bindings forward
  omega

theorem reverse_slot (n l j r q : Nat) (hj : j < n) (hq : q ≤ 1)
    (hl : r + q ≤ l) (hr : l - r - q ≤ n - j - 1) :
    (n - j - 1) * 9 - (l - r - q) * 6 + (9 - q * 6) =
    (n - j) * 9 - (l - r) * 6 := by omega

theorem budget (tokens blocks statements lets : Nat) :
    (tokens * 14 + blocks * 9 + statements * 10 + lets * 3)
      + (tokens * 2 + blocks * 16 + statements * 8) =
    tokens * 16 + blocks * 25 + statements * 18 + lets * 3 := by omega

#print axioms reachable
#print axioms wrap_is_wrong
#print axioms materialize
#print axioms fields
#print axioms arrives
#print axioms ends
#print axioms emission
#print axioms reverse_slot
#print axioms budget

end glean.distance
