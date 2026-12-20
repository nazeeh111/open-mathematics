import Direct.ExplainAlone

/-! Disjoint contributions of the missed terms. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Table

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {U : Table I E}
variable {t : ℕ} {S : Finset I}

/-- The cost of imposing the missed terms is additive, by uniqueness. -/
theorem Thin.additive (h : U.Thin t) (S : Finset I) :
    (U.misses S).card * (U.clear S).card ≤ (U.fixed S true).card * 2^t := by
  have sub : (U.misses S).biUnion (U.alone S) ⊆ U.fixed S true := by
    intro X hx
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hx
    exact U.alone_true S e he
  have eq : ((U.misses S).biUnion (U.alone S)).card =
      ∑ e ∈ U.misses S, (U.alone S e).card :=
    card_biUnion (fun e _ j _ => U.apart S e j)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (card_le_card sub))
  rw [eq,sum_mul]
  simpa using sum_le_sum
    (fun e (he : e ∈ U.misses S) => h.one_term he)

/-- Either choice of label has many raw inputs giving the same
value on all completions on S. -/
theorem Thin.forced (h : U.Thin t) (short : S.card < t) (b : Bool) :
    (U.misses S).card * size I ≤ (U.fixed S b).card * 2^t * 4 := by
  have key : (U.misses S).card * (U.clear S).card ≤ (U.fixed S b).card * 2^t := by
    cases b
    · rw [mul_comm]
      exact Nat.mul_le_mul (card_le_card (U.clear_false S)) (h.misses_le S)
    exact h.additive S
  have le := Nat.mul_le_mul_left (U.misses S).card (h.clear_bound short)
  rw [mul_comm 4, ← mul_assoc] at le
  exact le.trans (Nat.mul_le_mul_right 4 key)

end Table

end Direct.Explain
