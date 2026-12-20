import Direct.ExplainPlane

/-! Robust recovery at larger error allowances. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Plane
open Table

variable {I J E M G L P K B : Type} [DecidableEq I] [Fintype I]
  [Fintype J] [DecidableEq J] [Fintype E] [Fintype M]
  [Fintype G] [Nonempty G] [Fintype L] [Nonempty L]
  [DecidableEq B] [Field K] {U : Table I E} {V : Table I M}
  {d s t : ℕ} {R : E → Finset B} {C : I → Finset B}
  {p : Finset I → Finset J → K} {m : Map J Bool} {b : Bool}

/-- Every sufficiently accurate answer gives a cover if the number
of disjoint extensions beats the degree-dependent leakage allowance.
The inequality is stated in counts, so there are no rounding choices. -/
theorem Local.robust {k : ℕ} (a : Local U V G L P s k) (cap : d ≤ s)
    (h : V.Thin t) (cost : U.Charges R C)
    (low : totalBelow (d+1) p) (short : d < t)
    (good : V.leakage p m b * 2^(2+t+d) < k * (size I * size J))
    {S : Finset I} (found : Walk.answer p S) :
    S.card ≤ d ∧ (V.misses S).card < k ∧
      ∃ T, covers R T ∧ T.card ≤ 2*S.card := by
  obtain ⟨D,z⟩ := choose_monomial (raw p S) found.1
  have top : Top p S D := ⟨z,found.2⟩
  have bound : S.card + D.card ≤ d := le_of_not_gt (fun he => z.1 (low _ _ he))
  have le := h.leak top (by omega) m b
  have cmp : 2^(2+t+S.card+D.card) ≤ (2:ℕ)^(2+t+d) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have strong := (le.trans (Nat.mul_le_mul_left _ cmp)).trans_lt good
  rw [mul_assoc] at strong
  have few : (V.misses S).card < k := Nat.lt_of_mul_lt_mul_right strong
  have emp : U.misses S = ∅ := by
    ext e
    simp only [not_mem_empty,iff_false]
    exact fun he => not_le_of_gt few (a.many S (by omega) (e := e) (mem_filter.mp he).2)
  exact ⟨by omega,few,by simpa [emp] using cost.cover S⟩

end Plane

end Direct.Explain
