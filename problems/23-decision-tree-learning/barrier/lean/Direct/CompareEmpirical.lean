import Direct.CompareOptimize

/-! The count on weighted examples and a uniform deviation event for the final fit. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def costs (t : DT I) (m : Input I → ℕ) : Weights I := fun P b =>
  ∑ x, m x * mistake P t (.leaf b) x

theorem empirical (t u : DT I) (m : Input I → ℕ) (P : Pattern I) :
    value (costs t m) P u = ∑ x, m x * mistake P t u x := by
  induction u generalizing P with
  | leaf => rfl
  | ask i l r hl hr =>
    rw [value,hl,hr,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases b : x i <;> simp [mistake,branch_case,Tree.run,b]

def uniformEvent (t : DT I) (m : Input I → ℕ) (s Z : ℕ) :=
  ∀ u : DT I, u.leaves ≤ s →
    (let pred := 2^Fintype.card I * ∑ x, m x * mistake ∅ t u x
     let risk := (∑ x, m x) * errors ∅ t u
     pred ≤ risk + Z ∧ risk ≤ pred + Z)

theorem transfer {t : DT I} {s Z : ℕ} {m : Input I → ℕ}
    (e : uniformEvent t m s Z) (D : Family I) {u : DT I}
    (ok : feasible D ∅ u) (cap : u.leaves ≤ s) :
    let v := solve D (costs t m) s ∅ s
    v.leaves ≤ s ∧ (∑ x, m x) * errors ∅ t v ≤ (∑ x, m x) * errors ∅ t u + 2*Z := by
  let v := solve D (costs t m) s ∅ s
  have fine : v.leaves ≤ s :=
    (admissible D (costs t m) ∅ s s ((leaf_positive u).trans_le cap) le_rfl).2
  have fit : value (costs t m) ∅ v ≤ value (costs t m) ∅ u :=
    optimal_fit D _ _ _ _ u ok cap le_rfl
  rw [empirical,empirical] at fit
  have c := Nat.mul_le_mul_left (2^Fintype.card I) fit
  have left := (e v fine).2
  have right := (e _ cap).1
  refine ⟨fine,?_⟩
  change (∑ x, m x) * errors ∅ t v ≤ _
  omega

end Direct.Compare
