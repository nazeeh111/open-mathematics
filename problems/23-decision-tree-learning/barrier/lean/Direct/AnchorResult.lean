import Direct.AnchorEarly
import Direct.AnchorRate

/-! The actual shifted tree and its finite joint error bound. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

/-- Only the coefficients below the second cutoff enter this tree. Its input
is relative to the given anchor. Queries can be translated by swapping edges. -/
def compile (K : Type) [Field K] (t : DT I) (d n : ℕ) (a : Input I) :=
  plan d n (low (6*d) (lifted K t a)) ∅ (start d (lifted K t a))

theorem is_tree (K : Type) [Field K] (t : DT I) (d n : ℕ) (a : Input I) :
    fresh (compile K t d n a) ∧ within n (compile K t d n a) :=
  ⟨(plan_ok _ _ _ _ _).1,(plan_ok _ _ _ _ _).2.2⟩

def missedBy (K : Type) [Field K] (t : DT I) (d n m : ℕ) (w : sample I) :=
  (start d (lifted K t w.1)).card ≤ m ∧
    (compile K t d n w.1).run w.2 ≠ t.run (flip w.1 (full w.2))

theorem miss_split {t : DT I} {d m n k : ℕ}
    (quota : (d-1)^k * m < d^k) (w : sample I) (h : missedBy K t d n m w) :
    reachable t d w ∨ dangerous K t d (w.2,w.1) ∨ liveHigh K t d (w.2,w.1) ∨
      scarce n k (compile K t d n w.1) w.2 := by
  by_cases a : reachable t d w
  · exact .inl a
  right
  by_cases b : dangerous K t d (w.2,w.1)
  · exact .inl b
  right
  by_cases c : liveHigh K t d (w.2,w.1)
  · exact .inl c
  right
  have e : decide (lifted K t w.1 (full w.2) ≠ 0) = t.run (flip w.1 (full w.2)) := by
    cases hz : t.run (flip w.1 (full w.2)) <;> simp [lifted,hz]
  have cap : (d-1)^(0+k) * (start d (lifted K t w.1)).card < d^(0+k) := by
    rw [zero_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h.1) quota
  have eq := false_early a b c n (.root) cap
  simp only [fix_empty,e] at eq
  exact eq h.2

theorem finite_error (K : Type) [Field K] (t : DT I) (d n m k : ℕ)
    (quota : (d-1)^k * m < d^k) :
    ratMass (missedBy K t d n m) ≤
      3 * (t.leaves : ℚ) * (2/3:ℚ)^d + toss n k := by
  let bad := fun w : sample I => dangerous K t d (w.2,w.1)
  let big := fun w : sample I => liveHigh K t d (w.2,w.1)
  let cap := fun w : sample I => scarce n k (compile K t d n w.1) w.2
  have sc := scarce_all (compile K t d n) (fun a => (is_tree _ _ _ _ a).1) n k
  have d1 : ratMass bad ≤ (t.leaves : ℚ)*(2/3)^d :=
    (mass_swap (dangerous K t d)).le.trans (danger_mass K t d)
  have d2 : ratMass big ≤ (t.leaves : ℚ)*(2/3)^d :=
    (mass_swap (liveHigh K t d)).le.trans ((high_mass K t d).trans (paths_exp t d))
  have e : ratMass (missedBy K t d n m) ≤ ratMass (reachable t d) +
      (ratMass bad + (ratMass big + ratMass cap)) :=
    (mass_le (miss_split quota)).trans ((mass_join _ _).trans
      (add_le_add le_rfl ((mass_join _ _).trans
        (add_le_add le_rfl (mass_join _ _)))))
  have w : ratMass cap ≤ toss n k := sc
  linarith [adaptive_exp t d]

end Hunt

end Direct.Anchor
