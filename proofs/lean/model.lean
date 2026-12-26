import intent_header

/- The executable uses the same transitions as these proofs. The four words
   address a checked frame and report its byte, error and diagnostic counts. -/
namespace Glean
open leanonme.jolt_spec leanonme.cavity_core

abbrev Cursor := unified_cavity
abbrev Address := pass_h_carrier

def origin : Cursor :=
  let z : Address := ⟨0, 0, 0, 0⟩
  ⟨z, .direct_resident, 0, 0, z, z, 0, z, 0, 0, 0, 0, 0⟩

def move (a b : Address) : cavity_transition :=
  let delta := pass_h_involution a b
  coupled_cavity_transition delta delta (b.w2.toNat - (a.w2.toNat : Int)) 1 1

theorem origin_confined : cavity_confined origin := by
  exact ⟨rfl, rfl, rfl⟩

theorem follow (s : Cursor) (b : Address) :
    ((move s.particle b).fwd s).particle = b := by
  show pass_h_involution s.particle (pass_h_involution s.particle b) = b
  have h : pass_h_involution s.particle (pass_h_involution s.particle b) =
      pass_h_involution (pass_h_involution b s.particle) s.particle := by
    simp only [pass_h_involution, UInt32.xor_comm]
  exact h.trans (pass_h_involution_exact b s.particle)

theorem forward_backward (a b : Address) (s : Cursor) :
    (move a b).rev ((move a b).fwd s) = s := (move a b).h_left_inv s

theorem backward_forward (a b : Address) (s : Cursor) :
    (move a b).fwd ((move a b).rev s) = s := (move a b).h_right_inv s

theorem confined (s : Cursor) (b : Address) (h : cavity_confined s) :
    cavity_confined ((move s.particle b).fwd s) :=
  (move s.particle b).h_preserves_confinement s h

def advance (s : Cursor) (xs : List Address) : Cursor :=
  xs.foldl (fun c b => (move c.particle b).fwd c) s

def rewind (s : Cursor) (xs : List Address) : Cursor → Cursor :=
  match xs with
  | [] => id
  | b :: bs => (move s.particle b).rev ∘ rewind ((move s.particle b).fwd s) bs

theorem rewind_path (s : Cursor) (xs : List Address) :
    rewind s xs (advance s xs) = s := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    change (move s.particle b).rev (rewind _ bs (advance _ bs)) = s
    rw [ih, forward_backward]

theorem path_confined (s : Cursor) (xs : List Address) (h : cavity_confined s) :
    cavity_confined (advance s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons b bs ih => exact ih _ (confined s b h)

theorem select_frame {α : Type} (frames : Array α) (s : Cursor) (b : Address) :
    frames[((move s.particle b).fwd s).particle.w0.toNat]? = frames[b.w0.toNat]? := by
  rw [follow]

#print axioms origin_confined
#print axioms follow
#print axioms forward_backward
#print axioms backward_forward
#print axioms confined
#print axioms rewind_path
#print axioms path_confined
#print axioms select_frame
/-- A slot holds only a post-import header. Lookup uses the complete source
    prefix, including comments, so source positions in the header agree. -/
def selectHeader {α : Type} (key : String) : List (String × α) → Option (String × α)
  | [] => none
  | entry :: rest =>
    if entry.1 = key then some entry else selectHeader key rest

theorem header_exact {α : Type} (key : String) (slots : List (String × α))
    (entry : String × α) (hit : selectHeader key slots = some entry) :
    entry ∈ slots ∧ entry.1 = key := by
  induction slots with
  | nil => simp [selectHeader] at hit
  | cons h t ih =>
    simp only [selectHeader] at hit
    split at hit
    · rename_i eq
      have hx := Option.some.inj hit
      subst entry
      exact ⟨List.mem_cons_self, eq⟩
    · have ht := ih hit
      exact ⟨List.mem_cons_of_mem _ ht.1, ht.2⟩

#print axioms header_exact

/-! the meaning of a quantum program. the source is a stream of commands, the ones a journey of examples/quantum.glean says.
an address is the set of the sites that stand at one, and a site is any natural number. an amplitude is four whole numbers,
a + b w + c w^2 + d w^3 with w the eighth root of one, over the root of the weight the state carries. an instruction is a gate
given as a table, done on the sites that stand under it. a readout is the amplitude or the likelihood at an address.

the machine gathers: a new amplitude is the sum over the columns of its row. the meaning scatters: every old amplitude is sent
to every row of its column. the two are written apart so that one can be held against the other. -/
namespace Quantum

/-- a + b w + c w^2 + d w^3 -/
structure Amp where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace Amp
def zero : Amp := ⟨0, 0, 0, 0⟩
def add (x y : Amp) : Amp := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
/-- the product, with w^4 = -1 -/
def mul (x y : Amp) : Amp :=
  ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩
/-- every w turned the other way -/
def conj (x : Amp) : Amp := ⟨x.a, -x.d, -x.c, -x.b⟩
def over (x : Amp) (n : Int) : Amp := ⟨x.a / n, x.b / n, x.c / n, x.d / n⟩
/-- over the root of two: (w - w^3) / 2 times the amplitude -/
def eased (x : Amp) : Amp := ⟨(x.b - x.d) / 2, (x.a + x.c) / 2, (x.b + x.d) / 2, (x.c - x.a) / 2⟩
/-- the likelihood p + r root two, before the weight is divided out -/
def likelihood (x : Amp) : Int × Int :=
  (x.a * x.a + x.b * x.b + x.c * x.c + x.d * x.d, x.a * (x.b - x.d) + x.c * (x.b + x.d))
end Amp

/-- the sites that stand at one, in rising order -/
abbrev Address := List Nat

def stands (x : Address) (s : Nat) : Bool := x.contains s

/-- the address with site s standing as bit says -/
def put : Address → Nat → Bool → Address
  | [], s, bit => if bit then [s] else []
  | t :: rest, s, bit =>
    if s < t then (if bit then s :: t :: rest else t :: rest)
    else if s = t then (if bit then t :: rest else rest)
    else t :: put rest s bit

/-- how the sites under a gate stand in an address: bit t is the t-th site -/
def pattern (x : Address) : List Nat → Nat
  | [] => 0
  | s :: rest => (if stands x s then 1 else 0) + 2 * pattern x rest

/-- the address with the sites under a gate standing as the bits of r say -/
def place (x : Address) : List Nat → Nat → Address
  | [], _ => x
  | s :: rest, r => place (put x s (r % 2 = 1)) rest (r / 2)

private theorem mem_put_other (x : Address) (s t : Nat) (bit : Bool) (different : t ≠ s) :
    t ∈ put x s bit ↔ t ∈ x := by
  induction x with
  | nil => cases bit <;> simp_all [put]
  | cons a xs ih =>
    rw [put]
    split
    · cases bit <;> simp_all
    · split
      · cases bit <;> simp_all
      · simp only [List.mem_cons, ih]

private theorem mem_put_self (x : Address) (s : Nat) (bit : Bool) (ordered : x.Pairwise (· < ·)) :
    s ∈ put x s bit ↔ bit = true := by
  induction x with
  | nil => cases bit <;> simp [put]
  | cons a xs ih =>
    obtain ⟨ahead, tail⟩ := List.pairwise_cons.mp ordered
    by_cases lt : s < a
    · have missing : s ∉ a :: xs := by
        intro h
        rcases List.mem_cons.mp h with h | h
        · omega
        · have := ahead s h
          omega
      rw [put, ite_eq_left lt]
      cases bit <;> simp_all
    · rw [put, ite_eq_right lt]
      by_cases equal : s = a
      · have missing : s ∉ xs := by
          intro h
          have := ahead s h
          omega
        rw [ite_eq_left equal]
        cases bit <;> simp_all
      · rw [ite_eq_right equal]
        simp [equal, ih tail]

theorem put_ordered (x : Address) (s : Nat) (bit : Bool) (ordered : x.Pairwise (· < ·)) :
    (put x s bit).Pairwise (· < ·) := by
  induction x with
  | nil => cases bit <;> simp [put]
  | cons a xs ih =>
    obtain ⟨ahead, tail⟩ := List.pairwise_cons.mp ordered
    by_cases lt : s < a
    · rw [put, ite_eq_left lt]
      cases bit
      · exact ordered
      · apply List.pairwise_cons.mpr
        refine ⟨?_, ordered⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact lt
        · exact Nat.lt_trans lt (ahead t ht)
    · rw [put, ite_eq_right lt]
      by_cases equal : s = a
      · rw [ite_eq_left equal]
        cases bit
        · exact tail
        · exact ordered
      · rw [ite_eq_right equal]
        refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
        intro t ht
        by_cases h : t = s
        · omega
        · exact ahead t ((mem_put_other xs s t bit h).mp ht)

theorem stands_put_self (x : Address) (s : Nat) (bit : Bool) (ordered : x.Pairwise (· < ·)) :
    stands (put x s bit) s = bit := by
  apply Bool.eq_iff_iff.mpr
  simpa only [stands, List.contains_iff_mem] using mem_put_self x s bit ordered

theorem stands_put_other (x : Address) (s t : Nat) (bit : Bool) (different : t ≠ s) :
    stands (put x s bit) t = stands x t := by
  apply Bool.eq_iff_iff.mpr
  simpa only [stands, List.contains_iff_mem] using mem_put_other x s t bit different

theorem place_spectator (x : Address) (sites : List Nat) (row t : Nat) (spectator : t ∉ sites) :
    stands (place x sites row) t = stands x t := by
  induction sites generalizing x row with
  | nil => rfl
  | cons s tail ih =>
    have other : t ≠ s := fun h => spectator (List.mem_cons.mpr (Or.inl h))
    have outside : t ∉ tail := fun h => spectator (List.mem_cons.mpr (Or.inr h))
    rw [place, ih _ _ outside, stands_put_other x s t _ other]

theorem place_ordered (x : Address) (sites : List Nat) (row : Nat) (ordered : x.Pairwise (· < ·)) :
    (place x sites row).Pairwise (· < ·) := by
  induction sites generalizing x row with
  | nil => exact ordered
  | cons s tail ih =>
    rw [place]
    exact ih _ _ (put_ordered x s _ ordered)

theorem pattern_place (x : Address) (sites : List Nat) (row : Nat)
    (ordered : x.Pairwise (· < ·)) (distinct : sites.Nodup) (bound : row < 2 ^ sites.length) :
    pattern (place x sites row) sites = row := by
  induction sites generalizing x row with
  | nil =>
    have zero : row = 0 := by
      simp only [List.length_nil, Nat.pow_zero] at bound
      omega
    exact zero.symm
  | cons s tail ih =>
    obtain ⟨outside, remainder⟩ := List.nodup_cons.mp distinct
    have half : row / 2 < 2 ^ tail.length := by
      simp only [List.length_cons, Nat.pow_succ] at bound
      omega
    let bit := decide (row % 2 = 1)
    let entry := put x s bit
    change (if stands (place entry tail (row / 2)) s then 1 else 0) +
      2 * pattern (place entry tail (row / 2)) tail = row
    rw [place_spectator entry tail (row / 2) s outside]
    rw [show stands entry s = bit from stands_put_self x s bit ordered]
    rw [ih entry (row / 2) (put_ordered x s bit ordered) remainder half]
    have low : (if bit then 1 else 0) = row % 2 := by
      by_cases one : row % 2 = 1
      · simp [bit, one]
      · have zero : row % 2 = 0 := by omega
        simp [bit, zero]
    rw [low]
    omega

/-- add to a sparse table, where an absent entry carries the zero amplitude -/
def bump {Key : Type} [DecidableEq Key] : List (Key × Amp) → Key → Amp → List (Key × Amp)
  | [], x, v => if v = Amp.zero then [] else [(x, v)]
  | (y, u) :: rest, x, v =>
    if y = x then
      let sum := u.add v
      if sum = Amp.zero then rest else (y, sum) :: rest
    else (y, u) :: bump rest x v

/-- a gate: the sites it is on, the whole number it makes with its adjoint, and its table from column to row -/
structure Gate where
  arity : Nat
  norm : Int
  table : List ((Nat × Nat) × Amp)

def Gate.entry (g : Gate) (r c : Nat) : Amp := ((g.table.lookup (r, c)).getD Amp.zero)

/-- the table read the other way, with every w turned -/
def Gate.adjoint (g : Gate) : Gate := { g with table := g.table.map fun ((r, c), a) => ((c, r), a.conj) }

abbrev Amps := List (Address × Amp)

def at_ (ψ : Amps) (x : Address) : Amp := (ψ.lookup x).getD Amp.zero

def mapAmps (f : Amp → Amp) (ψ : Amps) : Amps :=
  ψ.filterMap fun (x, a) => let b := f a; if b = Amp.zero then none else some (x, b)

/-- the gate done: every amplitude is sent from its column to every row -/
def scatter (g : Gate) (sites : List Nat) (ψ : Amps) : Amps :=
  ψ.foldl (fun acc xv =>
    (List.range (2 ^ g.arity)).foldl (fun acc r =>
      bump acc (place xv.1 sites r) ((g.entry r (pattern xv.1 sites)).mul xv.2)) acc) []

/-- what a journey has made: the bits of a site, the sites under a gate, the gates, the amplitudes and the weight -/
structure World where
  bits : Nat := 0
  sites : List (Nat × Nat) := []
  gates : List (Nat × Gate) := []
  amps : Amps := []
  weight : Int := 0

def World.site (w : World) (t : Nat) : Nat := (w.sites.lookup t).getD 0
def World.under (w : World) (k : Nat) : List Nat := (List.range k).map w.site
def World.gate (w : World) (g : Nat) : Gate := (w.gates.lookup g).getD ⟨0, 0, []⟩

def setSite : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], t, v => [(t, v)]
  | (u, s) :: rest, t, v => if u = t then (u, s ^^^ v) :: rest else (u, s) :: setSite rest t v

def setGate : List (Nat × Gate) → Nat → (Gate → Gate) → List (Nat × Gate)
  | [], g, f => [(g, f ⟨0, 0, []⟩)]
  | (h, x) :: rest, g, f => if h = g then (h, f x) :: rest else (h, x) :: setGate rest g f

/-- the commands of the public stream: the laws a journey asks for, and `back acts` -/
inductive Command where
  | spans (bits : Nat)
  | sited (t j word : Nat)
  | shaped (g k : Nat) (n : Int)
  | given (g r c : Nat) (a : Amp)
  | lays (k c : Nat) (a : Amp)
  | weighed (n : Int)
  | acts (g : Nat)
  | back (g : Nat)
  | eases
  | lessens (n : Int)

def step (w : World) : Command → World
  | .spans bits => { w with bits := w.bits + bits }
  | .sited t j word => { w with sites := setSite w.sites t (word * 2 ^ (64 * j)) }
  | .shaped g k n => { w with gates := setGate w.gates g fun x => { x with arity := x.arity + k, norm := x.norm + n } }
  | .given g r c a => { w with gates := setGate w.gates g fun x => { x with table := bump x.table (r, c) a } }
  | .lays k c a => { w with amps := bump w.amps (place [] (w.under k) c) a }
  | .weighed n => { w with weight := w.weight + n }
  | .acts g => let x := w.gate g
    { w with amps := scatter x (w.under x.arity) w.amps, weight := w.weight * x.norm }
  | .back g => let x := w.gate g
    { w with amps := mapAmps (fun a => a.over x.norm) (scatter x.adjoint (w.under x.arity) w.amps), weight := w.weight / x.norm }
  | .eases => { w with amps := mapAmps Amp.eased w.amps, weight := w.weight / 2 }
  | .lessens n => { w with amps := mapAmps (fun a => a.over n) w.amps, weight := w.weight / (n * n) }

/-- the meaning of a stream from an entry state -/
def run (entry : World) (stream : List Command) : World := stream.foldl step entry

/-- the readouts: the amplitude where the first k sites stand as c says, its likelihood, and the likelihoods of all -/
def World.reads (w : World) (k c : Nat) : Amp := at_ w.amps (place [] (w.under k) c)
def World.holds (w : World) (k c : Nat) (a : Amp) : Bool := w.reads k c = a
def World.weighs (w : World) (k c : Nat) (p r : Int) : Bool := (w.reads k c).likelihood = (p, r)
def World.whole (w : World) : Bool :=
  w.amps.foldl (fun s xv => (s.1 + xv.2.likelihood.1, s.2 + xv.2.likelihood.2)) (0, 0) = (w.weight, 0)

/-- nothing but the weight: no address holds an amplitude -/
def World.empty (w : World) : Bool := w.amps.all fun xv => xv.2 = Amp.zero

def split : List Command :=
  [.shaped 0 1 2, .given 0 0 0 ⟨1, 0, 0, 0⟩, .given 0 0 1 ⟨1, 0, 0, 0⟩, .given 0 1 0 ⟨1, 0, 0, 0⟩, .given 0 1 1 ⟨-1, 0, 0, 0⟩]

/-- case 4 of the common order: the rows 3/5, -4/5 and 4/5, 3/5 from nought leave 3/5 and 4/5 -/
def unitary : List Command :=
  [.spans 8, .shaped 0 1 25, .given 0 0 0 ⟨3, 0, 0, 0⟩, .given 0 0 1 ⟨-4, 0, 0, 0⟩, .given 0 1 0 ⟨4, 0, 0, 0⟩, .given 0 1 1 ⟨3, 0, 0, 0⟩,
   .lays 0 0 ⟨1, 0, 0, 0⟩, .weighed 1, .acts 0]

theorem unitary_meant :
    let w := run {} unitary
    (w.holds 1 0 ⟨3, 0, 0, 0⟩ && w.holds 1 1 ⟨4, 0, 0, 0⟩ && w.weighs 1 0 9 0 && w.weighs 1 1 16 0 && w.whole && w.weight == 25) = true := by
  decide

/-- an entry given in two parts is the entry given once: `given` adds, as the law does -/
theorem given_adds :
    let parts := run {} ([.spans 8, .shaped 0 1 25, .given 0 0 0 ⟨1, 0, 0, 0⟩, .given 0 0 0 ⟨2, 0, 0, 0⟩] ++ unitary.drop 3)
    (parts.holds 1 0 ⟨3, 0, 0, 0⟩ && parts.holds 1 1 ⟨4, 0, 0, 0⟩ && parts.whole && parts.weight == 25) = true := by
  decide

/-- and the way back leaves one and nothing -/
theorem unitary_returned :
    let w := run {} (unitary ++ [.back 0])
    (w.holds 1 0 ⟨1, 0, 0, 0⟩ && w.holds 1 1 ⟨0, 0, 0, 0⟩ && w.whole && w.weight == 1) = true := by
  decide

theorem unitary_split_entry :
    let commands := unitary.flatMap fun command => match command with
      | .given 0 0 0 _ => [.given 0 0 0 ⟨1, 0, 0, 0⟩, .given 0 0 0 ⟨2, 0, 0, 0⟩]
      | _ => [command]
    (run {} commands).amps = (run {} unitary).amps ∧
      (run {} commands).weight = (run {} unitary).weight := by
  decide

theorem unitary_sparse_returned :
    let entry := run {} unitary.dropLast
    let returned := run {} (unitary ++ [.back 0])
    returned.amps = entry.amps ∧ returned.weight = entry.weight := by
  decide

/-- case 5: the same turn where another site stands at one, on that site split -/
def relative : List Command :=
  [.spans 8, .sited 1 0 1] ++ split ++
  [.shaped 1 2 25, .given 1 0 0 ⟨5, 0, 0, 0⟩, .given 1 2 2 ⟨5, 0, 0, 0⟩,
   .given 1 1 1 ⟨3, 0, 0, 0⟩, .given 1 1 3 ⟨-4, 0, 0, 0⟩, .given 1 3 1 ⟨4, 0, 0, 0⟩, .given 1 3 3 ⟨3, 0, 0, 0⟩,
   .lays 0 0 ⟨1, 0, 0, 0⟩, .weighed 1, .acts 0, .acts 1]

theorem relative_meant :
    let w := run {} relative
    (w.holds 2 0 ⟨5, 0, 0, 0⟩ && w.holds 2 2 ⟨0, 0, 0, 0⟩ && w.holds 2 1 ⟨3, 0, 0, 0⟩ && w.holds 2 3 ⟨4, 0, 0, 0⟩ && w.whole && w.weight == 50) = true := by
  decide

/-- case 6: a turn by (3 + 4i)/5 between two splits leaves (4 + 2i)/5 and (1 - 2i)/5 -/
def complex : List Command :=
  [.spans 8] ++ split ++ [.shaped 1 1 25, .given 1 0 0 ⟨5, 0, 0, 0⟩, .given 1 1 1 ⟨3, 0, 4, 0⟩,
   .lays 0 0 ⟨1, 0, 0, 0⟩, .weighed 1, .acts 0, .acts 1, .acts 0, .lessens 2]

theorem complex_meant :
    let w := run {} complex
    (w.holds 1 0 ⟨4, 0, 2, 0⟩ && w.holds 1 1 ⟨1, 0, -2, 0⟩ && w.weighs 1 0 20 0 && w.weighs 1 1 5 0 && w.whole && w.weight == 25) = true := by
  decide

/-- case 2: a split, an eighth turn, a split, and a second site that follows the first -/
def interference : List Command :=
  [.spans 8] ++ split ++ [.shaped 1 1 1, .given 1 0 0 ⟨1, 0, 0, 0⟩, .given 1 1 1 ⟨0, 1, 0, 0⟩,
   .shaped 2 2 1, .given 2 0 0 ⟨1, 0, 0, 0⟩, .given 2 3 1 ⟨1, 0, 0, 0⟩, .given 2 2 2 ⟨1, 0, 0, 0⟩, .given 2 1 3 ⟨1, 0, 0, 0⟩,
   .lays 0 0 ⟨1, 0, 0, 0⟩, .weighed 1, .acts 0, .acts 1, .acts 0, .sited 1 0 1, .acts 2]

theorem interference_meant :
    let w := run {} interference
    (w.weighs 2 0 2 1 && w.weighs 2 3 2 (-1) && w.weighs 2 1 0 0 && w.weighs 2 2 0 0 && w.whole && w.weight == 4) = true := by
  decide

/-- case 13: a width of 2^64 + 3. the first site is split and site 2^64 + 2 follows it -/
def wide : List Command :=
  [.spans 65, .sited 1 0 2, .sited 1 1 1] ++ split ++
  [.shaped 2 2 1, .given 2 0 0 ⟨1, 0, 0, 0⟩, .given 2 3 1 ⟨1, 0, 0, 0⟩, .given 2 2 2 ⟨1, 0, 0, 0⟩, .given 2 1 3 ⟨1, 0, 0, 0⟩,
   .lays 0 0 ⟨1, 0, 0, 0⟩, .weighed 1, .acts 0, .acts 2]

theorem wide_meant :
    let w := run {} wide
    (w.site 1 == 2 ^ 64 + 2 && at_ w.amps [] == ⟨1, 0, 0, 0⟩ && at_ w.amps [0, 2 ^ 64 + 2] == ⟨1, 0, 0, 0⟩ && w.whole && w.weight == 2) = true := by
  decide

end Quantum

#print axioms Quantum.unitary_meant
#print axioms Quantum.given_adds
#print axioms Quantum.unitary_returned
#print axioms Quantum.unitary_split_entry
#print axioms Quantum.unitary_sparse_returned
#print axioms Quantum.relative_meant
#print axioms Quantum.complex_meant
#print axioms Quantum.interference_meant
#print axioms Quantum.wide_meant

end Glean

namespace glean

namespace quantum_return

open leanonme.cavity_core

/-- the ordered composition of the admitted instructions. the source is indexed by its
    natural length. reversal starts with the last instruction and uses the same source. -/
def cavity_word : (n : Nat) → (Fin n → cavity_transition) → cavity_transition
  | 0, _ =>
      { fwd := id
        rev := id
        h_left_inv := fun _ => rfl
        h_right_inv := fun _ => rfl
        h_preserves_confinement := fun _ h => h }
  | n + 1, instruction =>
      let earlier := cavity_word n (fun i => instruction i.castSucc)
      let last := instruction (Fin.last n)
      { fwd := fun s => last.fwd (earlier.fwd s)
        rev := fun s => earlier.rev (last.rev s)
        h_left_inv := fun s => by rw [last.h_left_inv, earlier.h_left_inv]
        h_right_inv := fun s => by rw [earlier.h_right_inv, last.h_right_inv]
        h_preserves_confinement := fun s h =>
          last.h_preserves_confinement _ (earlier.h_preserves_confinement s h) }

theorem cavity_word_reverse_order (n : Nat) (instruction : Fin (n + 1) → cavity_transition)
    (s : unified_cavity) :
    (cavity_word (n + 1) instruction).rev s =
      (cavity_word n (fun i => instruction i.castSucc)).rev ((instruction (Fin.last n)).rev s) := rfl

theorem cavity_word_forward_backward (n : Nat) (instruction : Fin n → cavity_transition)
    (s : unified_cavity) : (cavity_word n instruction).rev ((cavity_word n instruction).fwd s) = s :=
  (cavity_word n instruction).h_left_inv s

theorem cavity_word_backward_forward (n : Nat) (instruction : Fin n → cavity_transition)
    (s : unified_cavity) : (cavity_word n instruction).fwd ((cavity_word n instruction).rev s) = s :=
  (cavity_word n instruction).h_right_inv s

theorem cavity_word_confined (n : Nat) (instruction : Fin n → cavity_transition)
    (s : unified_cavity) (h : cavity_confined s) : cavity_confined ((cavity_word n instruction).fwd s) :=
  (cavity_word n instruction).h_preserves_confinement s h

/-- the first inverse step from an executed endpoint recovers the entire preceding prefix state. -/
theorem cavity_word_previous_prefix (n : Nat) (instruction : Fin (n + 1) → cavity_transition)
    (s : unified_cavity) :
    (instruction (Fin.last n)).rev ((cavity_word (n + 1) instruction).fwd s) =
      (cavity_word n (fun i => instruction i.castSucc)).fwd s :=
  (instruction (Fin.last n)).h_left_inv _

/-- derive an address move from the current and preceding source slots. -/
def address_step (first : Glean.Address) {n : Nat} (source : Fin n → Glean.Address)
    (i : Fin n) : cavity_transition :=
  Glean.move (if i.val = 0 then first else
    source ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩) (source i)

private theorem address_step_prefix (first : Glean.Address) (n : Nat) (source : Fin (n + 1) → Glean.Address) :
    (fun i : Fin n => address_step first source i.castSucc) =
      address_step first (fun i : Fin n => source i.castSucc) := by
  funext i
  simp only [address_step, Fin.val_castSucc]
  rfl

private theorem address_step_last (first : Glean.Address) (n : Nat) (source : Fin (n + 2) → Glean.Address) :
    address_step first source (Fin.last (n + 1)) =
      Glean.move (source (Fin.last n).castSucc) (source (Fin.last (n + 1))) := by
  simp [address_step, Fin.val_last]
  rfl

/-- the word on native moves visits its last source address. -/
theorem address_word_follows (n : Nat) (source : Fin (n + 1) → Glean.Address)
    (entry : unified_cavity) :
    ((cavity_word (n + 1) (address_step entry.particle source)).fwd entry).particle =
      source (Fin.last n) := by
  induction n with
  | zero =>
    change ((address_step entry.particle source (Fin.last 0)).fwd entry).particle = _
    simpa [address_step] using Glean.follow entry (source (Fin.last 0))
  | succ n prior =>
    change ((address_step entry.particle source (Fin.last (n + 1))).fwd
      ((cavity_word (n + 1) (fun i => address_step entry.particle source i.castSucc)).fwd entry)).particle = _
    rw [address_step_last, address_step_prefix]
    let earlier := (cavity_word (n + 1) (address_step entry.particle (fun i => source i.castSucc))).fwd entry
    have hp : earlier.particle = source (Fin.last n).castSucc := prior (fun i => source i.castSucc)
    change ((Glean.move (source (Fin.last n).castSucc) (source (Fin.last (n + 1)))).fwd earlier).particle = _
    rw [← hp]
    exact Glean.follow earlier (source (Fin.last (n + 1)))

/-- the address word rewinds all coupled state, including generations. -/
theorem address_word_returned (n : Nat) (source : Fin n → Glean.Address)
    (entry : unified_cavity) :
    let path := cavity_word n (address_step entry.particle source)
    path.rev (path.fwd entry) = entry ∧ path.fwd (path.rev entry) = entry :=
  ⟨cavity_word_forward_backward n (address_step entry.particle source) entry,
   cavity_word_backward_forward n (address_step entry.particle source) entry⟩

/-- the two parts of the source retain their original positions. -/
theorem cavity_word_forward_cut (n m : Nat) (instruction : Fin (n + m) → cavity_transition)
    (entry : unified_cavity) :
    (cavity_word (n + m) instruction).fwd entry =
      (cavity_word m (fun j => instruction (Fin.natAdd n j))).fwd
        ((cavity_word n (fun i => instruction (Fin.castAdd m i))).fwd entry) := by
  induction m with
  | zero => rfl
  | succ m prior =>
    change (instruction (Fin.last (n + m))).fwd
        ((cavity_word (n + m) (fun i => instruction i.castSucc)).fwd entry) = _
    rw [prior (fun i => instruction i.castSucc)]
    rfl

theorem cavity_word_backward_cut (n m : Nat) (instruction : Fin (n + m) → cavity_transition)
    (ending : unified_cavity) :
    (cavity_word (n + m) instruction).rev ending =
      (cavity_word n (fun i => instruction (Fin.castAdd m i))).rev
        ((cavity_word m (fun j => instruction (Fin.natAdd n j))).rev ending) := by
  induction m generalizing ending with
  | zero => rfl
  | succ m prior =>
    change (cavity_word (n + m) (fun i => instruction i.castSucc)).rev
        ((instruction (Fin.last (n + m))).rev ending) = _
    rw [prior (fun i => instruction i.castSucc)]
    rfl

theorem cavity_word_resume (n m : Nat) (instruction : Fin (n + m) → cavity_transition)
    (entry : unified_cavity) :
    (cavity_word m (fun j => instruction (Fin.natAdd n j))).rev
        ((cavity_word (n + m) instruction).fwd entry) =
      (cavity_word n (fun i => instruction (Fin.castAdd m i))).fwd entry := by
  rw [cavity_word_forward_cut n m instruction, cavity_word_forward_backward]

end quantum_return

end glean

#print axioms glean.quantum_return.cavity_word_reverse_order
#print axioms glean.quantum_return.cavity_word_forward_backward
#print axioms glean.quantum_return.cavity_word_backward_forward
#print axioms glean.quantum_return.cavity_word_confined
#print axioms glean.quantum_return.cavity_word_previous_prefix
#print axioms glean.quantum_return.address_word_follows
#print axioms glean.quantum_return.address_word_returned
#print axioms Glean.Quantum.place_spectator
#print axioms Glean.Quantum.place_ordered
#print axioms Glean.Quantum.pattern_place
#print axioms glean.quantum_return.cavity_word_forward_cut
#print axioms glean.quantum_return.cavity_word_backward_cut
#print axioms glean.quantum_return.cavity_word_resume
