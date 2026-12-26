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

/-- an amplitude added where one stands under the same key, an address or a row and column -/
def bump {Key : Type} [DecidableEq Key] : List (Key × Amp) → Key → Amp → List (Key × Amp)
  | [], x, v => [(x, v)]
  | (y, u) :: rest, x, v => if y = x then (y, u.add v) :: rest else (y, u) :: bump rest x v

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
    { w with amps := (scatter x.adjoint (w.under x.arity) w.amps).map (fun xv => (xv.1, xv.2.over x.norm)), weight := w.weight / x.norm }
  | .eases => { w with amps := w.amps.map (fun xv => (xv.1, xv.2.eased)), weight := w.weight / 2 }
  | .lessens n => { w with amps := w.amps.map (fun xv => (xv.1, xv.2.over n)), weight := w.weight / (n * n) }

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
#print axioms Quantum.relative_meant
#print axioms Quantum.complex_meant
#print axioms Quantum.interference_meant
#print axioms Quantum.wide_meant

end Glean
