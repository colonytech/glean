import model

namespace water

open leanonme.cavity_core

def bit_word (b : Bool) : UInt32 := if b then 1 else 0

def carry_label (left right : Bool) : Glean.Address :=
  ⟨bit_word left, bit_word right, 0, 0⟩

def carry_read (s : unified_cavity) : Nat :=
  s.particle.w0.toNat + s.particle.w1.toNat

def carry_flip (left right : Bool) : cavity_transition :=
  Glean.move (carry_label left right) (carry_label (!left) right)

theorem carry_observed (left right : Bool) (s : unified_cavity)
    (h : s.particle = carry_label left right) :
    carry_read s = (bit_word left).toNat + (bit_word right).toNat ∧
      carry_read ((carry_flip left right).fwd s) =
        (bit_word (!left)).toNat + (bit_word right).toNat ∧
      (carry_flip left right).rev ((carry_flip left right).fwd s) = s := by
  refine ⟨?_, ?_, (carry_flip left right).h_left_inv s⟩
  · simp [carry_read, h, carry_label]
  · have hr : ((carry_flip left right).fwd s).particle = carry_label (!left) right := by
      rw [carry_flip, ← h]
      exact Glean.follow s _
    simp [carry_read, hr, carry_label]

def joint_answer (left right : Bool) : Bool × Bool × Bool := (left, right, left ^^ right)

theorem joint_project (a b : Bool) :
    (∃ right, (joint_answer a right).1 = a ∧ (joint_answer a right).2.1 = b) ∧
    (∃ right, (joint_answer a right).1 = a ∧ (joint_answer a right).2.2 = b) ∧
    (∃ left, (joint_answer left a).2.1 = a ∧ (joint_answer left a).2.2 = b) := by
  refine ⟨⟨b, rfl, rfl⟩, ⟨a ^^ b, rfl, ?_⟩, ⟨a ^^ b, rfl, ?_⟩⟩ <;>
    cases a <;> cases b <;> rfl

theorem joint_triples :
    ([(false, false), (false, true), (true, false), (true, true)].map
      fun (a, b) => joint_answer a b) =
      [(false, false, false), (false, true, true), (true, false, true), (true, true, false)] := by
  decide

#print axioms carry_observed
#print axioms joint_project
#print axioms joint_triples

end water
