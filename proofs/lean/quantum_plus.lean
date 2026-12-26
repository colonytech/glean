import quantum_matrix

namespace Glean.Quantum.PlusRecord

open MatrixRoundtrip

def source : List Command :=
  [.spans 2, .sited 1 0 1, .shaped 0 2 1,
   .given 0 0 0 (real 1), .given 0 3 1 (real 1), .given 0 2 2 (real 1), .given 0 1 3 (real 1),
   .lays 2 0 (real 1), .lays 2 1 (real 1), .weighed 2]

def prepared : World := run {} source
def copied : World := step prepared (.acts 0)
def returned : World := step copied (.back 0)

def pair_index (system record : Fin 2) : Fin 4 :=
  ⟨system.val + 2 * record.val, by have hs := system.isLt; have hr := record.isLt; omega⟩

def entry (world : World) (x y : Fin 4) : Amp :=
  (world.reads 2 x.val).mul (world.reads 2 y.val).conj

def trace_record (world : World) : Matrix 2 := fun i j =>
  sum 2 (fun r => entry world (pair_index i r) (pair_index j r))

def trace_system (world : World) : Matrix 2 := fun i j =>
  sum 2 (fun r => entry world (pair_index r i) (pair_index r j))

def plus_density : Matrix 2 := fun _ _ => real 1

def zero_density : Matrix 2 := fun i j => if i = 0 ∧ j = 0 then real 2 else Amp.zero

theorem copied_system : trace_record copied = scaledIdentity 2 1 := by
  funext i j
  decide +revert

theorem copied_record : trace_system copied = scaledIdentity 2 1 := by
  funext i j
  decide +revert

theorem returned_system : trace_record returned = plus_density := by
  funext i j
  decide +revert

theorem returned_record : trace_system returned = zero_density := by
  funext i j
  decide +revert

theorem retains_norm : prepared.weight = 2 ∧ copied.weight = 2 ∧ returned.weight = 2 := by decide

theorem recovers_input : (fun i : Fin 4 => returned.reads 2 i.val) =
    (fun i : Fin 4 => prepared.reads 2 i.val) := by
  funext i
  decide +revert

#print axioms copied_system
#print axioms copied_record
#print axioms returned_system
#print axioms returned_record
#print axioms retains_norm
#print axioms recovers_input

end Glean.Quantum.PlusRecord
