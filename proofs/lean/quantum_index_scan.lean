import quantum_index

namespace Glean.Quantum.NatLimbs

/-- a fixed-stride tile of a logical extent, empty past its end. -/
def tile_length (stride extent tile : Nat) : Nat :=
  min stride (extent - tile * stride)

theorem position_in_tile (stride extent tile offset : Nat) :
    offset < tile_length stride extent tile ↔
      offset < stride ∧ tile * stride + offset < extent := by
  unfold tile_length
  omega

theorem tiled_position (stride extent position : Nat) (positive : 0 < stride)
    (inside : position < extent) :
    position % stride < tile_length stride extent (position / stride) ∧
      position / stride * stride + position % stride = position := by
  have split := Nat.mod_add_div position stride
  have index_eq : position / stride * stride + position % stride = position := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact split
  refine ⟨(position_in_tile ..).mpr ⟨Nat.mod_lt position positive, ?_⟩, index_eq⟩
  rw [index_eq]
  exact inside

theorem tile_origin_unique (stride tile offset : Nat) (positive : 0 < stride)
    (inside : offset < stride) :
    (tile * stride + offset) / stride = tile ∧
      (tile * stride + offset) % stride = offset := by
  rw [Nat.mul_comm tile stride, Nat.add_comm]
  simp [Nat.add_mul_div_left _ _ positive, (Nat.div_eq_zero_iff_lt positive).mpr inside,
    Nat.mod_eq_of_lt inside]

def tile_stride : Nat := 4611686018427387904

theorem native_tile_count (extent tile : Nat) :
    tile_length tile_stride extent tile < 2 ^ 63 := by
  have size := Nat.min_le_left tile_stride (extent - tile * tile_stride)
  have fits : tile_stride < 2 ^ 63 := by decide
  exact Nat.lt_of_le_of_lt size fits

theorem native_tile_index (tile offset : Nat) (tiles : tile < 4) (inner : offset < tile_stride) :
    tile * tile_stride + offset < base := by
  change offset < 4611686018427387904 at inner
  change tile * 4611686018427387904 + offset < 18446744073709551616
  omega

theorem native_tile_word (tile offset : Nat) (tiles : tile < 4) (inner : offset < tile_stride) :
    (UInt64.ofNat tile * UInt64.ofNat tile_stride + UInt64.ofNat offset).toNat =
      tile * tile_stride + offset := by
  have h : tile * tile_stride + offset < 2 ^ 64 := native_tile_index tile offset tiles inner
  have tile_fit : tile < 2 ^ 64 := by omega
  have offset_fit : offset < 2 ^ 64 := by
    exact Nat.lt_trans inner (by decide)
  have product_fit : tile * tile_stride < 2 ^ 64 := by
    exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) h
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt tile_fit, Nat.mod_eq_of_lt (show tile_stride < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt product_fit, Nat.mod_eq_of_lt offset_fit, Nat.mod_eq_of_lt h]

theorem native_tile_increment (digit : Nat) (inside : digit < base) :
    (UInt64.ofNat digit + 1).toNat = (digit + 1) % base := by
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
  change digit < 2 ^ 64 at inside
  rw [Nat.mod_eq_of_lt inside]
  rfl

theorem native_nonzero_count (count : Nat) (digit : UInt64)
    (fits : count + (if digit == 0 then 0 else 1) < base) :
    (UInt64.ofNat count + (if digit == 0 then 0 else 1)).toNat =
      count + (if digit == 0 then 0 else 1) := by
  change count + (if digit == 0 then 0 else 1) < 2 ^ 64 at fits
  cases zero : digit == 0 with
  | true =>
    simp only [zero, ite_true, Nat.add_zero] at fits ⊢
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
  | false =>
    simp only [zero, Bool.false_eq_true, ite_false] at fits ⊢
    have prior : count < 2 ^ 64 := by omega
    simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt prior, Nat.mod_eq_of_lt fits]

theorem native_recover_extent (old next : Nat) (growth : Bool)
    (update : next = old + (if growth then 1 else 0)) (fits : next < base) :
    (UInt64.ofNat next - (if growth then 1 else 0)).toNat = old := by
  let amount : UInt64 := if growth then 1 else 0
  have amount_exact : amount.toNat = if growth then 1 else 0 := by
    cases growth <;> rfl
  have next_exact : (UInt64.ofNat next).toNat = next := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show next < 2 ^ 64 from fits)]
  have fits_sub : amount ≤ UInt64.ofNat next := by
    rw [UInt64.le_iff_toNat_le, amount_exact, next_exact, update]
    exact Nat.le_add_left ..
  change (UInt64.ofNat next - amount).toNat = old
  rw [UInt64.toNat_sub_of_le _ _ fits_sub, next_exact, amount_exact, update, Nat.add_sub_cancel]

theorem native_tiled_position (extent position : Nat) (extent_fits : extent ≤ base)
    (inside : position < extent) :
    position / tile_stride < 4 ∧
      position % tile_stride < tile_length tile_stride extent (position / tile_stride) ∧
      position / tile_stride * tile_stride + position % tile_stride = position := by
  have fits : position < 4 * tile_stride := Nat.lt_of_lt_of_le inside extent_fits
  have stride_positive : 0 < tile_stride := by decide
  exact ⟨(Nat.div_lt_iff_lt_mul stride_positive).mpr fits,
    tiled_position tile_stride extent position stride_positive inside⟩

#print axioms native_tiled_position
#print axioms position_in_tile
#print axioms tiled_position
#print axioms tile_origin_unique
#print axioms native_tile_count
#print axioms native_tile_word
#print axioms native_tile_increment
#print axioms native_nonzero_count
#print axioms native_recover_extent

end Glean.Quantum.NatLimbs

namespace Glean.Quantum.NatLimbs.CarryScan

def indicator (digit : Nat) : Nat := if digit = 0 then 0 else 1

def nonzero_count : List Nat → Nat
  | [] => 0
  | digit :: rest => indicator digit + nonzero_count rest

def up (count digit : Nat) : Nat :=
  if count = 0 then (if digit + 1 < base then digit + 1 else 0) else digit

def down (count digit : Nat) : Nat :=
  if count = 0 then (if digit = 0 then base - 1 else digit - 1) else digit

/-- each native forward position reads the nonzero count of the already updated low positions. -/
def scan : Nat → List Nat → List Nat
  | _, [] => []
  | count, digit :: rest =>
    let updated := up count digit
    updated :: scan (count + indicator updated) rest

/-- the reverse position reads the same updated low positions, before those positions are restored. -/
def rewind : Nat → List Nat → List Nat
  | _, [] => []
  | count, digit :: rest =>
    let restored_high := rewind (count + indicator digit) rest
    down count digit :: restored_high

def full (digits : List Nat) : Bool := digits.all (fun digit => digit + 1 == base)

def growth_marker (digits : List Nat) : Bool :=
  decide (digits.getLast? = some 1 ∧ nonzero_count digits = 1)

theorem nonzero_count_zero (digits : List Nat) :
    nonzero_count digits = 0 ↔ digits.all (fun digit => digit == 0) = true := by
  induction digits with
  | nil => simp [nonzero_count]
  | cons digit rest ih =>
    by_cases zero : digit = 0 <;> simp [nonzero_count, indicator, zero, ih]

theorem scan_digit (count : Nat) (slots : List Nat) (index : Nat) :
    (scan count slots)[index]? =
      (slots[index]?).map (up (count + nonzero_count ((scan count slots).take index))) := by
  induction slots generalizing count index with
  | nil => simp [scan]
  | cons digit rest ih =>
    cases index with
    | zero => simp [scan, nonzero_count]
    | succ index =>
      simp only [scan, List.getElem?_cons_succ, List.take_succ_cons, nonzero_count]
      rw [ih, Nat.add_assoc]

theorem rewind_digit (count : Nat) (slots : List Nat) (index : Nat) :
    (rewind count slots)[index]? =
      (slots[index]?).map (down (count + nonzero_count (slots.take index))) := by
  induction slots generalizing count index with
  | nil => simp [rewind]
  | cons digit rest ih =>
    cases index with
    | zero => simp [rewind, nonzero_count]
    | succ index =>
      simp only [rewind, List.getElem?_cons_succ, List.take_succ_cons, nonzero_count]
      rw [ih, Nat.add_assoc]

theorem scan_length (count : Nat) (slots : List Nat) : (scan count slots).length = slots.length := by
  induction slots generalizing count with
  | nil => rfl
  | cons digit rest ih => simp [scan, ih]

theorem scan_disabled (count : Nat) (slots : List Nat) (nonzero : count ≠ 0) :
    scan count slots = slots := by
  induction slots generalizing count with
  | nil => rfl
  | cons digit rest ih =>
    have more : count + indicator digit ≠ 0 := by omega
    simp [scan, up, nonzero, ih _ more]

theorem scan_shape (digits : List Nat) (bounded : ∀ digit ∈ digits, digit < base) :
    scan 0 (digits ++ [0]) = if full digits then increment digits else increment digits ++ [0] := by
  induction digits with
  | nil =>
    have fits : 1 < base := base_multiple
    simp [scan, up, full, increment, fits]
  | cons digit rest ih =>
    have bound := bounded digit (List.mem_cons.mpr (Or.inl rfl))
    have tails : ∀ word ∈ rest, word < base :=
      fun word present => bounded word (List.mem_cons.mpr (Or.inr present))
    change up 0 digit :: scan (0 + indicator (up 0 digit)) (rest ++ [0]) = _
    by_cases fits : digit + 1 < base
    · have written : up 0 digit = digit + 1 := by simp [up, fits]
      have count : indicator (digit + 1) ≠ 0 := by simp [indicator]
      have not_full : full (digit :: rest) = false := by simp [full, Nat.ne_of_lt fits]
      rw [written, Nat.zero_add, scan_disabled _ _ count, not_full]
      simp [increment, fits]
    · have at_limit : digit + 1 = base := by omega
      have written : up 0 digit = 0 := by simp [up, fits]
      have remains : full (digit :: rest) = full rest := by simp [full, at_limit]
      rw [written, Nat.zero_add, show indicator 0 = 0 by rfl, remains, ih tails]
      cases old_full : full rest <;> simp [increment, fits]

theorem nonzero_count_positive (digits : List Nat) (known : normalized digits) (nonempty : digits ≠ []) :
    0 < nonzero_count digits := by
  induction digits with
  | nil => exact (nonempty rfl).elim
  | cons digit rest ih =>
    by_cases empty : rest = []
    · subst rest
      have positive : 0 < digit := known.2
      simp [nonzero_count, indicator, Nat.ne_of_gt positive]
    · have positive := ih (normalized_tail digit rest known) empty
      change 0 < indicator digit + nonzero_count rest
      omega

private theorem increment_has_digit (digits : List Nat) : increment digits ≠ [] := by
  cases digits with
  | nil => simp [increment]
  | cons digit rest =>
    rw [increment]
    split <;> simp

theorem marker_increment (digits : List Nat) (known : normalized digits) :
    growth_marker (increment digits) = full digits := by
  induction digits with
  | nil => decide
  | cons digit rest ih =>
    have bound := known.1 digit (List.mem_cons.mpr (Or.inl rfl))
    have tail_known := normalized_tail digit rest known
    by_cases fits : digit + 1 < base
    · have not_full : full (digit :: rest) = false := by simp [full, Nat.ne_of_lt fits]
      rw [increment, ite_eq_left fits, not_full]
      by_cases empty : rest = []
      · subst rest
        have positive : 0 < digit := known.2
        simp [growth_marker, List.getLast?_cons, Nat.ne_of_gt positive]
      · have tail_has := nonzero_count_positive rest tail_known empty
        have count : nonzero_count ((digit + 1) :: rest) ≠ 1 := by
          change indicator (digit + 1) + nonzero_count rest ≠ 1
          have marked : indicator (digit + 1) = 1 := by simp [indicator]
          omega
        simp [growth_marker, count]
    · have at_limit : digit + 1 = base := by omega
      have remains : full (digit :: rest) = full rest := by simp [full, at_limit]
      rw [increment, ite_eq_right fits, remains, ← ih tail_known]
      simp [growth_marker, nonzero_count, indicator, List.getLast?_cons_of_ne_nil (increment_has_digit rest)]

theorem nonzero_count_append (low high : List Nat) :
    nonzero_count (low ++ high) = nonzero_count low + nonzero_count high := by
  induction low with
  | nil => simp [nonzero_count]
  | cons digit rest ih => simp [nonzero_count, ih, Nat.add_assoc]

theorem marker_zeros (digits : List Nat) :
    growth_marker digits =
      decide (digits.getLast? = some 1 ∧ digits.dropLast.all (fun digit => digit == 0) = true) := by
  by_cases empty : digits = []
  · subst digits
    decide
  · let high := digits.getLast empty
    have split_digits : digits.dropLast ++ [high] = digits := List.dropLast_concat_getLast empty
    rw [← split_digits]
    simp only [growth_marker, List.getLast?_concat, List.dropLast_concat, nonzero_count_append]
    by_cases one : high = 1
    · simp [one, nonzero_count, indicator, nonzero_count_zero]
    · simp [one]

#print axioms scan_digit
#print axioms rewind_digit
#print axioms scan_shape
#print axioms marker_increment
#print axioms marker_zeros

private theorem digit_down_up (count digit : Nat) (admitted : digit < base) :
    down count (up count digit) = digit := by
  by_cases start : count = 0
  · by_cases fits : digit + 1 < base
    · simp [up, down, start, fits]
    · have last : base - 1 = digit := by omega
      simp [up, down, start, fits, last]
  · simp [up, down, start]

private theorem digit_up_down (count digit : Nat) (admitted : digit < base) :
    up count (down count digit) = digit := by
  by_cases start : count = 0
  · by_cases zero : digit = 0
    · subst digit
      have limit : ¬ base - 1 + 1 < base := by have := base_positive; omega
      simp [up, down, start, limit]
    · have restored : digit - 1 + 1 = digit := by omega
      simp [up, down, start, zero, restored, admitted]
  · simp [up, down, start]

theorem rewind_scan (count : Nat) (slots : List Nat)
    (bounded : ∀ digit ∈ slots, digit < base) : rewind count (scan count slots) = slots := by
  induction slots generalizing count with
  | nil => rfl
  | cons digit rest ih =>
    have digit_ok := bounded digit (List.mem_cons.mpr (Or.inl rfl))
    have rest_ok : ∀ word ∈ rest, word < base :=
      fun word present => bounded word (List.mem_cons.mpr (Or.inr present))
    simp only [scan, rewind]
    rw [digit_down_up _ _ digit_ok, ih _ rest_ok]

theorem scan_rewind (count : Nat) (slots : List Nat)
    (bounded : ∀ digit ∈ slots, digit < base) : scan count (rewind count slots) = slots := by
  induction slots generalizing count with
  | nil => rfl
  | cons digit rest ih =>
    have digit_ok := bounded digit (List.mem_cons.mpr (Or.inl rfl))
    have rest_ok : ∀ word ∈ rest, word < base :=
      fun word present => bounded word (List.mem_cons.mpr (Or.inr present))
    simp only [scan, rewind]
    rw [digit_up_down _ _ digit_ok, ih _ rest_ok]

/-- the fixed extent and saved count can be recovered from the occupied result slots. -/
theorem scan_refines_increment (source : List Nat) (known : normalized source) :
    let result := increment source
    let after := scan 0 (source ++ [0])
    let growth := growth_marker result
    after = result ++ (if growth then [] else [0]) ∧
      result.length = source.length + (if growth then 1 else 0) ∧
      result.length - (if growth then 1 else 0) = source.length ∧
      nonzero_count after = nonzero_count result ∧
      after.getLast?.getD 0 = (if growth then 1 else 0) ∧
      rewind 0 after = source ++ [0] := by
  dsimp only
  rw [marker_increment source known]
  have shape := scan_shape source known.1
  have dimension := scan_length 0 (source ++ [0])
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at dimension
  have bounded : ∀ digit ∈ source ++ [0], digit < base := by
    intro digit present
    rcases List.mem_append.mp present with prior | extra
    · exact known.1 digit prior
    · rw [List.mem_singleton.mp extra]
      exact base_positive
  refine ⟨?_, ?_, ?_, ?_, ?_, rewind_scan 0 (source ++ [0]) bounded⟩
  · cases grew : full source <;> simp [shape, grew]
  · cases grew : full source <;> simp [shape, grew] at dimension ⊢ <;> omega
  · cases grew : full source <;> simp [shape, grew] at dimension ⊢ <;> omega
  · cases grew : full source <;> simp [shape, grew, nonzero_count_append, nonzero_count, indicator]
  · cases grew : full source with
    | false => simp [shape, grew]
    | true =>
      have marked : growth_marker (increment source) = true := (marker_increment source known).trans grew
      have top : (increment source).getLast? = some 1 := (of_decide_eq_true marked).1
      simp [shape, grew, top]

#print axioms rewind_scan
#print axioms scan_rewind
#print axioms scan_refines_increment

/-- discard the spare only when its observed final value is zero. -/
def active_result (source : List Nat) : List Nat :=
  let slots := scan 0 (source ++ [0])
  if slots.getLast?.getD 0 = 0 then slots.dropLast else slots

def recovered_length (result : List Nat) : Nat :=
  result.length - (if growth_marker result then 1 else 0)

/-- reconstruct the fixed slots using only the observed active result and its extent. -/
def restore (result : List Nat) : List Nat :=
  let slots := result ++ (if growth_marker result then [] else [0])
  (rewind 0 slots).take (recovered_length result)

theorem active_eq_increment (source : List Nat) (known : normalized source) :
    active_result source = increment source := by
  rcases scan_refines_increment source known with ⟨shape, _, _, _, spare, _⟩
  unfold active_result
  dsimp only
  rw [spare, shape]
  cases growth_marker (increment source) <;> simp

theorem recover_extent (source : List Nat) (known : normalized source) :
    recovered_length (active_result source) = source.length := by
  rw [active_eq_increment source known]
  exact (scan_refines_increment source known).2.2.1

theorem restore_active (source : List Nat) (known : normalized source) :
    restore (active_result source) = source := by
  rw [active_eq_increment source known]
  rcases scan_refines_increment source known with ⟨shape, _, length, _, _, reverse⟩
  unfold restore recovered_length
  dsimp only
  rw [← shape, reverse, length, List.take_append_length]

private theorem increment_after_decrement (result : List Nat) (known : normalized result)
    (nonempty : result ≠ []) : increment (decrement result) = result := by
  have positive := positive_decode result known nonempty
  calc
    increment (decrement result) = increment (decrement (encode (decode result))) :=
      congrArg (fun digits => increment (decrement digits)) (encode_decode result known).symm
    _ = encode (decode result) := borrow_carry (decode result) positive
    _ = result := encode_decode result known

theorem restore_eq_decrement (result : List Nat) (known : normalized result) (nonempty : result ≠ []) :
    restore result = decrement result := by
  have previous := (decrement_spec result known).1
  have forward : active_result (decrement result) = result :=
    (active_eq_increment _ previous).trans (increment_after_decrement result known nonempty)
  exact (congrArg restore forward).symm.trans (restore_active _ previous)

theorem active_restore (result : List Nat) (known : normalized result) (nonempty : result ≠ []) :
    active_result (restore result) = result := by
  rw [restore_eq_decrement result known nonempty, active_eq_increment _ (decrement_spec result known).1]
  exact increment_after_decrement result known nonempty

theorem active_encode (value : Nat) : active_result (encode value) = encode (value + 1) := by
  rw [active_eq_increment _ (encode_normalized value), increment_encode]

theorem restore_encode (value : Nat) (positive : 0 < value) :
    restore (encode value) = encode (value - 1) := by
  rw [restore_eq_decrement _ (encode_normalized value) (encode_nonempty positive), decrement_encode]

theorem scan_value (value : Nat) :
    decode (active_result (encode value)) = value + 1 := by
  rw [active_encode, decode_encode]

/-- undo the transient count by subtracting the indicator of each active digit. -/
def clear_count : Nat → List Nat → Nat
  | count, [] => count
  | count, digit :: rest => clear_count (count - indicator digit) rest

theorem clear_count_from (digits : List Nat) (initial : Nat) :
    clear_count (initial + nonzero_count digits) digits = initial := by
  induction digits with
  | nil => simp [nonzero_count, clear_count]
  | cons digit rest ih =>
    change clear_count (initial + (indicator digit + nonzero_count rest) - indicator digit) rest = initial
    have before : initial + (indicator digit + nonzero_count rest) - indicator digit =
        initial + nonzero_count rest := by omega
    rw [before]
    exact ih

theorem clear_after_scan (source : List Nat) (known : normalized source) :
    clear_count (nonzero_count (scan 0 (source ++ [0]))) (active_result source) = 0 := by
  rcases scan_refines_increment source known with ⟨_, _, _, count, _, _⟩
  rw [count, active_eq_increment source known]
  simpa only [Nat.zero_add] using clear_count_from (increment source) 0

#print axioms recover_extent
#print axioms restore_active
#print axioms active_restore
#print axioms scan_value
#print axioms clear_after_scan

end Glean.Quantum.NatLimbs.CarryScan
