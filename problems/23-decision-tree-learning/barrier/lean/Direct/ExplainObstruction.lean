import Direct.ExplainWalk
import Direct.ExplainCharge

/-! Consequences for any valid search output and for all polynomials on the large side. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Table

variable {I J E K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype E] [Field K] [DecidableEq L] {U : Table I E} {t : ℕ}
  {p : Finset I → Finset J → K} {m : Map J Bool} {b : Bool}
  {S : Finset I} {A : E → Finset L} {C : I → Finset L}

/-- The table need not be consulted by the randomized search.
Every correct answer extends to a cover of the indicated cost. -/
theorem Thin.from_answer (h : U.Thin t) (cost : U.Charges A C)
    (low : totalBelow t p) (good : U.Accurate t p m b)
    (found : Walk.answer p S) :
    S.card < t ∧ (U.misses S).card ≤ 2 ∧
      ∃ V, covers A V ∧ V.card ≤ 2*S.card + (U.misses S).card ∧ V.card ≤ 2*t := by
  obtain ⟨T,z⟩ := choose_monomial (raw p S) found.1
  have top : Top p S T := ⟨z,found.2⟩
  have sh : S.card + T.card < t := lt_of_not_ge (fun e => z.1 (low _ _ e))
  have two := h.two top sh good
  obtain ⟨V,safe,small⟩ := cost.cover S
  exact ⟨by omega,two,V,safe,small,by omega⟩

/-- Quantitative obstruction without a decoder. If every cover costs
more than D, even the absolute error on the support must be large. -/
theorem Thin.no_cover (h : U.Thin t) (cost : U.Charges A C)
    {D : ℕ} (hard : ∀ V, covers A V → D < V.card)
    {d : ℕ} (short : d < t) (low : totalBelow (d+1) p)
    (ne : ∃ X Z, p X Z ≠ 0) (m : Map J Bool) (b : Bool) :
    D * (size I * size J) <
      2*d * (size I * size J) + U.leakage p m b * 2^(2+t+d) := by
  obtain ⟨S,T,top,sh⟩ := pick_top low ne
  obtain ⟨V,safe,small⟩ := cost.cover S
  have high := hard V safe
  have le : D < 2*d + (U.misses S).card := by omega
  have pos : 0 < size I * size J := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  refine (Nat.mul_lt_mul_of_pos_right le pos).trans_le ?_
  rw [add_mul]
  apply Nat.add_le_add_left
  rw [← mul_assoc]
  exact (h.leak top (by omega) m b).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Table

end Direct.Explain
