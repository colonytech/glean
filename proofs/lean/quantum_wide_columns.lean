import quantum_cyclotomic_row

namespace Glean.Quantum.WideColumns

open Coeff ControlledT Cyclotomic CyclotomicRow NatLimbs WideProduct leanonme.cavity_core

def source_value (source : Option SignedAmp) : Amp :=
  (source.map SignedAmp.value).getD Amp.zero

def contribution (gate : SignedAmp) (source : Option SignedAmp) (lane : Fin 4) : Signed :=
  match source with
  | none => pack 0
  | some value => row_subtotal gate value lane 4

def column_subtotal (gate : Nat → SignedAmp) (source : Nat → Option SignedAmp) (lane : Fin 4) :
    Nat → Signed
  | 0 => pack 0
  | n + 1 => add (column_subtotal gate source lane n) (contribution (gate n) (source n) lane)

/-- the gate cells and the sparse state are the inputs of the existing scatter operation. -/
def output (gate source : Nat → Amp) : Nat → Amp
  | 0 => Amp.zero
  | n + 1 => (output gate source n).add ((gate n).mul (source n))

theorem coordinate_add (a b : Amp) (lane : Fin 4) :
    coordinate (a.add b) lane = coordinate a lane + coordinate b lane := by
  unfold coordinate
  split <;> rfl

theorem coordinate_zero (lane : Fin 4) : coordinate Amp.zero lane = 0 := by
  unfold coordinate
  split <;> rfl

theorem contribution_value (gate : SignedAmp) (source : Option SignedAmp) (lane : Fin 4) :
    value (contribution gate source lane) = coordinate (gate.value.mul (source_value source)) lane := by
  cases source with
  | none =>
    have zero : gate.value.mul Amp.zero = Amp.zero := by
      simp [Amp.mul, Amp.zero]
    simp [contribution, value_pack, source_value, zero, coordinate_zero]
  | some a => exact exact_wide_coordinate gate a lane

theorem exact_output (gate : Nat → SignedAmp) (source : Nat → Option SignedAmp)
    (lane : Fin 4) (columns : Nat) :
    value (column_subtotal gate source lane columns) =
      coordinate (output (fun c => (gate c).value) (fun c => source_value (source c)) columns) lane := by
  induction columns with
  | zero => simp [column_subtotal, output, value_pack, coordinate_zero]
  | succ n h =>
    rw [column_subtotal, output, value_add, contribution_value, coordinate_add, h]

theorem gate_address_output (gate : Gate) (sparse : Amps) (sites anchor : Address) (target : Nat)
    (lanes : Nat → SignedAmp) (stored : Nat → Option SignedAmp)
    (table : ∀ c, (lanes c).value = gate.entry target c)
    (source : ∀ c, source_value (stored c) = at_ sparse (place anchor sites c))
    (lane : Fin 4) :
    column_subtotal lanes stored lane (2 ^ gate.arity) =
      pack (coordinate (output (gate.entry target) (fun c => at_ sparse (place anchor sites c))
        (2 ^ gate.arity)) lane) := by
  apply value_injective
  rw [value_pack, exact_output]
  rw [show (fun c => (lanes c).value) = gate.entry target from funext table]
  rw [show (fun c => source_value (stored c)) = (fun c => at_ sparse (place anchor sites c))
    from funext source]

theorem next_column (gate : Nat → SignedAmp) (source : Nat → Option SignedAmp)
    (lane : Fin 4) (column : Nat) :
    let prior := column_subtotal gate source lane column
    let term := contribution (gate column) (source column) lane
    let next := column_subtotal gate source lane (column + 1)
    Sum.composed_digits prior term = next.limbs ∧
      (Dispatch.native_plan prior term).negative = next.negative := by
  exact ⟨Sum.composed_digits_exact _ _, Sum.composed_sign_exact _ _⟩

theorem contribution_budget (gate : SignedAmp) (source : Option SignedAmp) (lane : Fin 4)
    (gate_pitch source_pitch : Nat) (gate_fits : ∀ i, (gate.lane i).limbs.length ≤ gate_pitch)
    (source_fits : ∀ a, source = some a → ∀ i, (a.lane i).limbs.length ≤ source_pitch) :
    (value (contribution gate source lane)).natAbs ≤ 4 * base ^ (gate_pitch + source_pitch) := by
  cases source with
  | none => simp [contribution, value_pack]
  | some a => exact subtotal_budget gate a lane gate_pitch source_pitch gate_fits (source_fits a rfl) 4

theorem column_budget (gate : Nat → SignedAmp) (source : Nat → Option SignedAmp)
    (lane : Fin 4) (gate_pitch source_pitch : Nat)
    (gate_fits : ∀ c i, ((gate c).lane i).limbs.length ≤ gate_pitch)
    (source_fits : ∀ c a, source c = some a → ∀ i, (a.lane i).limbs.length ≤ source_pitch) (columns : Nat) :
    (value (column_subtotal gate source lane columns)).natAbs ≤ (columns * 4) * base ^ (gate_pitch + source_pitch) := by
  induction columns with
  | zero => simp [column_subtotal, value_pack]
  | succ n h =>
    rw [column_subtotal, value_add, Nat.add_mul, Nat.one_mul, Nat.add_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add h (contribution_budget _ _ _ _ _ (gate_fits n) (source_fits n)))

theorem column_extent (gate : Nat → SignedAmp) (source : Nat → Option SignedAmp)
    (lane : Fin 4) (gate_pitch source_pitch : Nat)
    (gate_fits : ∀ c i, ((gate c).lane i).limbs.length ≤ gate_pitch)
    (source_fits : ∀ c a, source c = some a → ∀ i, (a.lane i).limbs.length ≤ source_pitch)
    (columns : Nat) (carry_room : columns * 4 < base) :
    (column_subtotal gate source lane columns).limbs.length ≤ gate_pitch + source_pitch + 1 := by
  let kept := column_subtotal gate source lane columns
  let pitch := gate_pitch + source_pitch
  have abs_is_magnitude : (value kept).natAbs = decode kept.limbs := by
    cases sign : kept.negative <;> simp [value, sign]
  have fit : decode kept.limbs < base ^ (pitch + 1) := by
    rw [← abs_is_magnitude, Nat.pow_succ]
    have budget := column_budget gate source lane gate_pitch source_pitch gate_fits source_fits columns
    have positive := Nat.mul_lt_mul_of_pos_right carry_room (Nat.pow_pos base_positive (n := pitch))
    exact Nat.lt_of_le_of_lt budget (by simpa only [Nat.mul_comm] using positive)
  change kept.limbs.length ≤ pitch + 1
  by_cases enough : kept.limbs.length ≤ pitch + 1
  · exact enough
  · have nonempty : kept.limbs ≠ [] := by
      intro empty
      apply enough
      rw [empty]
      simp
    have physical := magnitude_floor kept.limbs kept.normalized nonempty
    have logical := Nat.pow_le_pow_right base_positive (show pitch + 1 ≤ kept.limbs.length - 1 by omega)
    omega

theorem native_carry_room (arity : Nat) (fits : arity ≤ 8) : 2 ^ arity * 4 < base := by
  have bound := Nat.pow_le_pow_right (show 0 < 2 by decide) fits
  have small : (2 : Nat) ^ 8 * 4 < base := by decide
  omega

theorem column_slot_fits (pitch columns column digit : Nat) (positive : 0 < pitch)
    (fit : pitch - 1 < base) (guard : columns ≤ (base - 1 - (pitch - 1)) / pitch)
    (inside_column : column ≤ columns) (inside_digit : digit < pitch) :
    column * pitch + digit < base := by
  have archive := (Nat.le_div_iff_mul_le positive).mp guard
  have step := Nat.mul_le_mul_right pitch inside_column
  omega

theorem column_slots_separate (pitch column earlier later : Nat) (within : earlier < pitch) :
    column * pitch + earlier < (column + 1) * pitch + later :=
  subtotal_rows_separate pitch column earlier later within

def retains (scan copy : glean.St) : glean.St := .all [scan, copy, scan.back]

/-- the real executable inverse closes over the retained output and its scratch. -/
theorem native_column_return (D : glean.Decl) (L : glean.Looks)
    (scan copy : glean.St) (r : glean.Names) (t : glean.Tables) (w : glean.World)
    (ok : (retains scan copy).ok D = true) (fits : D.fits w)
    (sound : (retains scan copy).sound D L r t w) :
    (retains scan copy).back.run D L r t ((retains scan copy).run D L r t w) = w :=
  glean.returns D L _ ok r t w fits sound

theorem native_scratch_return (D : glean.Decl) (L : glean.Looks)
    (scan copy : glean.St) (register : String) (r : glean.Names) (t : glean.Tables) (w : glean.World)
    (scan_ok : scan.ok D = true)
    (separate : glean.apart copy.writes (glean.marks D [scan]) = true)
    (scratch : register ∉ copy.writes)
    (fits : D.fits w) (sound : (retains scan copy).sound D L r t w) :
    (retains scan copy).run D L r t w register = w register := by
  change (glean.St.all ([scan] ++ ([copy] ++ [scan].reverse.map glean.St.back))).sound D L r t w at sound
  have sound_steps : glean.sounds D L r t ([scan] ++ ([copy] ++ [scan].reverse.map glean.St.back)) w := by
    simpa only [glean.St.all, glean.St.sound, glean.sounds, List.cons_append, List.nil_append,
      List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, List.append_nil, and_true] using sound
  have restored := glean.strung_core D L register [scan] [copy]
    (by simpa) (by simpa using And.intro separate scratch) r t w fits sound_steps
  simpa only [retains, glean.run_all, List.cons_append, List.nil_append, List.reverse_cons,
    List.reverse_nil, List.map_cons, List.map_nil, List.append_nil] using restored

theorem retained_column_cavity (gate : Nat → SignedAmp) (source : Nat → Option SignedAmp)
    (lane : Fin 4) (columns : Nat) (entry : unified_cavity) :
    let kept := column_subtotal gate source lane columns
    let path := add_transition kept
    (path.fwd entry).light_accum = entry.light_accum +
      coordinate (output (fun c => (gate c).value) (fun c => source_value (source c)) columns) lane ∧
      path.rev (path.fwd entry) = entry ∧ path.fwd (path.rev entry) = entry ∧
      (cavity_confined entry → cavity_confined (path.fwd entry)) := by
  dsimp only
  refine ⟨?_, (add_transition _).h_left_inv entry, (add_transition _).h_right_inv entry,
    (add_transition _).h_preserves_confinement entry⟩
  change entry.light_accum + value (column_subtotal gate source lane columns) = _
  rw [exact_output]

#print axioms exact_output
#print axioms gate_address_output
#print axioms next_column
#print axioms column_extent
#print axioms native_carry_room
#print axioms column_slot_fits
#print axioms column_slots_separate
#print axioms native_column_return
#print axioms native_scratch_return
#print axioms retained_column_cavity

end Glean.Quantum.WideColumns
