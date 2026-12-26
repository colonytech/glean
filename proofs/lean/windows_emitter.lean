import model

namespace Glean.WindowsEmitter

open leanonme.cavity_core

structure Arguments where
  first : UInt64
  second : UInt64
  third : UInt64
  fourth : UInt64
  deriving DecidableEq

structure SysV where
  rdi : UInt64
  rsi : UInt64
  rdx : UInt64
  rcx : UInt64
  deriving DecidableEq

structure Microsoft where
  rcx : UInt64
  rdx : UInt64
  r8 : UInt64
  r9 : UInt64
  deriving DecidableEq

def put_sysv (a : Arguments) : SysV := ⟨a.first, a.second, a.third, a.fourth⟩
def get_sysv (r : SysV) : Arguments := ⟨r.rdi, r.rsi, r.rdx, r.rcx⟩
def put_microsoft (a : Arguments) : Microsoft := ⟨a.first, a.second, a.third, a.fourth⟩
def get_microsoft (r : Microsoft) : Arguments := ⟨r.rcx, r.rdx, r.r8, r.r9⟩

/-- the typed c entry supplies exactly the lanes read by the unchanged emitter. -/
theorem entry_bridge (a : Arguments) : get_sysv (put_sysv (get_microsoft (put_microsoft a))) = a := by
  cases a
  rfl

/-- a typed sysv callback can call the ordinary native helper with all lanes intact. -/
theorem helper_bridge (helper : Arguments → UInt64) (a : Arguments) :
    helper (get_microsoft (put_microsoft (get_sysv (put_sysv a)))) = helper a := by
  cases a
  rfl

theorem sysv_alignment (stack slots : Nat) (aligned : stack % 16 = 8)
    (enough : 40 + 16 * slots ≤ stack) : (stack - (40 + 16 * slots)) % 16 = 0 := by omega

inductive Phase where
  | unmapped | writable | execute_pending | executable
  deriving DecidableEq

def Phase.write : Phase → Bool
  | .writable => true
  | _ => false

def Phase.execute : Phase → Bool
  | .execute_pending | .executable => true
  | _ => false

def Phase.dispatch : Phase → Bool
  | .executable => true
  | _ => false

def publish (allocated execute_read flushed : Bool) : Phase :=
  if allocated then
    if execute_read then
      if flushed then .executable else .unmapped
    else .unmapped
  else .unmapped

theorem write_xor_execute (phase : Phase) : !(phase.write && phase.execute) = true := by
  cases phase <;> decide

theorem publish_requires_success (allocated execute_read flushed : Bool) :
    (publish allocated execute_read flushed).dispatch = (allocated && execute_read && flushed) := by
  cases allocated <;> cases execute_read <;> cases flushed <;> decide

def dispatch (phase : Phase) (path : cavity_transition) (cavity : unified_cavity) : Option unified_cavity :=
  if phase.dispatch then some (path.fwd cavity) else none

theorem dispatch_confined (path : cavity_transition) (entry : unified_cavity) :
    dispatch .executable path entry = some (path.fwd entry) ∧
      path.rev (path.fwd entry) = entry ∧
      (cavity_confined entry → cavity_confined (path.fwd entry)) :=
  ⟨rfl, path.h_left_inv entry, path.h_preserves_confinement entry⟩

theorem dispatch_unmapped (path : cavity_transition) (entry : unified_cavity) :
    dispatch .unmapped path entry = none := rfl

#print axioms entry_bridge
#print axioms helper_bridge
#print axioms sysv_alignment
#print axioms write_xor_execute
#print axioms publish_requires_success
#print axioms dispatch_confined

end Glean.WindowsEmitter
