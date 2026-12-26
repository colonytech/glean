import model

namespace Glean.Quantum.NativePhase

private def real (v : Int) : Amp := ⟨v, 0, 0, 0⟩
private def imag (v : Int) : Amp := ⟨0, 0, v, 0⟩

def setup : List Command :=
  [.spans 3, .sited 1 0 1, .sited 2 0 2,
   .shaped 0 2 1,
   .given 0 0 0 (real 1), .given 0 1 1 (real 1), .given 0 2 2 (imag 1), .given 0 3 3 (imag (-1)),
   .shaped 1 1 25,
   .given 1 0 0 (real 3), .given 1 0 1 (real (-4)), .given 1 1 0 (real 4), .given 1 1 1 (real 3),
   .lays 3 0 (real 1), .lays 3 6 (real 1), .weighed 2]

def entry : World := run {} setup
def phase : World := step entry (.acts 0)
def mixed : World := step phase (.acts 1)
def unmixed : World := step mixed (.back 1)
def restored : World := step unmixed (.back 0)

def observes (w : World) (norm : Int) (amps : Fin 8 → Amp) : Bool :=
  w.weight == norm && w.whole && (List.finRange 8).all (fun index => w.holds 3 index.val (amps index))

def bell : Fin 8 → Amp
  | 0 | 6 => real 1
  | _ => Amp.zero

def phased_bell : Fin 8 → Amp
  | 0 => real 1
  | 6 => imag 1
  | _ => Amp.zero

def rotated : Fin 8 → Amp
  | 0 => real 3
  | 1 => real 4
  | 6 => imag 3
  | 7 => imag 4
  | _ => Amp.zero

theorem entry_bell : observes entry 2 bell = true := by decide

theorem controlled_phase : observes phase 2 phased_bell = true := by decide

theorem exact_mix : observes mixed 50 rotated = true := by decide

theorem exact_unmix : observes unmixed 2 phased_bell = true := by decide

theorem exact_restore : observes restored 2 bell = true := by decide

#print axioms entry_bell
#print axioms controlled_phase
#print axioms exact_mix
#print axioms exact_unmix
#print axioms exact_restore

end Glean.Quantum.NativePhase
