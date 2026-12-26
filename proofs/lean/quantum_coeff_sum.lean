import quantum_magnitude
import quantum_coeff_select
import glean.step

namespace Glean.Quantum.Coeff.Sum

open NatLimbs Dispatch leanonme.cavity_core

def addition_digits (left right : Signed) : List Nat :=
  Subtract.word_list (magnitude_word left right) (retained_extent left right)

theorem addition_digits_exact (left right : Signed) :
    addition_digits left right = encode (magnitude left + magnitude right) := by
  let digits := magnitude_word left right
  let width := span left right + 1
  let top := Subtract.top_extent digits width
  have canonical : Subtract.word_list digits top = encode (magnitude left + magnitude right) := by
    rw [← encode_decode _ (Subtract.top_normalizes digits width), Subtract.word_list_value,
      Subtract.top_preserves]
    exact congrArg encode (retained_value left right)
  have exact_extent := congrArg List.length canonical
  simp only [Subtract.word_list_length, magnitude, normalized_extent] at exact_extent
  change Subtract.word_list digits (retained_extent left right) = _
  rw [← exact_extent]
  exact canonical

def composed_digits (left right : Signed) : List Nat :=
  let plan := native_plan left right
  if plan.subtract then
    if plan.right_first then Subtract.retained_digits right left
    else Subtract.retained_digits left right
  else addition_digits left right

theorem composed_digits_exact (left right : Signed) :
    composed_digits left right = (add left right).limbs := by
  have result := congrArg Signed.limbs (dispatch_exact left right)
  rw [native_plan_exact] at result
  change encode (selected_magnitude left right (signed_plan left right)) = _ at result
  rw [← result]
  unfold composed_digits
  rw [native_plan_exact]
  by_cases subtract : (signed_plan left right).subtract = true
  · have ordered := switched_operands_ordered left right subtract
    by_cases first : (signed_plan left right).right_first = true
    · simp only [subtract, first, ite_true] at ordered ⊢
      simp [selected_magnitude, subtract, first, Subtract.retained_exact right left ordered, magnitude]
    · simp only [subtract, first, ite_true] at ordered ⊢
      simp [selected_magnitude, subtract, first, Subtract.retained_exact left right ordered, magnitude]
  · have adds : (signed_plan left right).subtract = false := by
      cases flag : (signed_plan left right).subtract
      · rfl
      · exact False.elim (subtract flag)
    simp [addition_digits_exact, selected_magnitude, adds]

theorem composed_sign_exact (left right : Signed) :
    (native_plan left right).negative = (add left right).negative := by
  have result := congrArg Signed.negative (dispatch_exact left right)
  rw [native_plan_exact] at result ⊢
  change (if selected_magnitude left right (signed_plan left right) = 0 then false
    else (signed_plan left right).negative) = _ at result
  rw [← result]
  by_cases empty : selected_magnitude left right (signed_plan left right) = 0
  · have total : value left + value right = 0 := by
      rw [← dispatch_value, apply_plan, empty]
      simp [value_from_parts]
    simpa [empty] using selector_zero_sign left right ((plan_zero left right).mpr total)
  · simp [empty]

theorem composed_result_exact (left right : Signed) :
    composed_digits left right = (add left right).limbs ∧
      (native_plan left right).negative = (add left right).negative ∧
      normalized (composed_digits left right) := by
  refine ⟨composed_digits_exact left right, composed_sign_exact left right, ?_⟩
  rw [composed_digits_exact]
  exact (add left right).normalized

theorem subtract_as_sum (left right : Signed) :
    composed_digits left (negate right) = (subtract left right).limbs ∧
      (native_plan left (negate right)).negative = (subtract left right).negative :=
  ⟨composed_digits_exact left (negate right), composed_sign_exact left (negate right)⟩

theorem composed_cavity_sum (left right : Signed) (entry : unified_cavity)
    (same_entry : pack entry.light_accum = left) :
    let step := add_transition right
    composed_digits left right = (pack (step.fwd entry).light_accum).limbs ∧
    (native_plan left right).negative = (pack (step.fwd entry).light_accum).negative ∧
    step.rev (step.fwd entry) = entry ∧ step.fwd (step.rev entry) = entry ∧
    (cavity_confined entry → cavity_confined (step.fwd entry)) := by
  dsimp only
  have obeys := cavity_add right entry
  rw [same_entry] at obeys
  rw [obeys.1]
  exact ⟨composed_digits_exact left right, composed_sign_exact left right,
    obeys.2.2.1, obeys.2.2.2.1, obeys.2.2.2.2⟩

/-- selector, the two stable guarded magnitude paths, retained sign, and selector cleanup. -/
def route_steps (choose add_words sub_words sign : glean.St) (is_sub is_add : glean.Ex) : List glean.St :=
  [choose, .when is_sub sub_words, .when is_add add_words, sign, choose.back]

theorem generated_inverse_order (choose add_words sub_words sign : glean.St) (is_sub is_add : glean.Ex) :
    (route_steps choose add_words sub_words sign is_sub is_add).reverse.map glean.St.back =
    [choose, sign.back, .when is_add add_words.back, .when is_sub sub_words.back, choose.back] := by
  simp [route_steps, glean.St.back, glean.back_back]

/-- the actual sealed schedule uses the existing kernel inverse, including the branch checks. -/
theorem generated_inverse_returns (D : glean.Decl) (L : glean.Looks)
    (choose add_words sub_words sign : glean.St) (is_sub is_add : glean.Ex)
    (r : glean.Names) (t : glean.Tables) (w : glean.World)
    (ok : (glean.St.all (route_steps choose add_words sub_words sign is_sub is_add)).ok D = true)
    (fits : D.fits w)
    (sound : (glean.St.all (route_steps choose add_words sub_words sign is_sub is_add)).sound D L r t w) :
    let code := glean.St.all (route_steps choose add_words sub_words sign is_sub is_add)
    code.back.run D L r t (code.run D L r t w) = w :=
  glean.returns D L _ ok r t w fits sound

#print axioms addition_digits_exact
#print axioms composed_digits_exact
#print axioms composed_sign_exact
#print axioms composed_result_exact
#print axioms subtract_as_sum
#print axioms composed_cavity_sum
#print axioms generated_inverse_order
#print axioms generated_inverse_returns

end Glean.Quantum.Coeff.Sum
