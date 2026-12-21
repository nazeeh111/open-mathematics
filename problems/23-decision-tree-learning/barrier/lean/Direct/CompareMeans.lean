import Direct.CompareEnd

/-! Estimating a masked pivotal mass using labeled examples of an increasing function. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

theorem increasing_turn {t : DT I} {f : Labels I} (tree : realizes t f)
    (up : Monotone f) {x : Input I} {j : I} (b : x j = false)
    (yes : t.run x = true) : t.run (turn j x) = true := by
  apply (as_set tree _).mpr
  refine up ?_ ((as_set tree x).mp yes)
  intro i hi
  obtain ⟨_,e⟩ := mem_filter.mp hi
  have ne : i ≠ j := fun h => by rw [h,b] at e;contradiction
  exact mem_filter.mpr ⟨mem_univ _,(other_bit ne x).trans e⟩

def corr (t : DT I) (j : I) (P : Pattern I) (x : Input I) : ℤ :=
  if matchesPins P x ∧ t.run x then (if x j then 1 else -1) else 0

theorem paired {t : DT I} {f : Labels I} (tree : realizes t f)
    (up : Monotone f) (j : I) (P : Pattern I) (free : ∀ b, (j,b) ∉ P)
    (x : Input I) : corr t j P x + corr t j P (turn j x) = (jumps P t j x : ℤ) := by
  have a := @increasing_turn I _ _ t f tree up x j
  have b := @increasing_turn I _ _ t f tree up (turn j x) j
  have invol : turn j (turn j x) = x := (turn j).left_inv _
  rw [turned,invol] at b
  simp only [corr,jumps,subset_case free,turned]
  by_cases e : matchesPins P x
  · cases z : x j <;> cases u : t.run x <;> cases v : t.run (turn j x) <;>
      simp [z,u,v,e] at a b ⊢
  simp [e]

theorem mean_identity {t : DT I} {f : Labels I} (tree : realizes t f)
    (up : Monotone f) (j : I) (P : Pattern I) (free : ∀ b, (j,b) ∉ P) :
    2 * (∑ x, corr t j P x) = ((active t j P).card : ℤ) := by
  have q := sum_congr (show (univ : Finset (Input I)) = univ from rfl) (fun x _ => paired tree up j P free x)
  rw [sum_add_distrib,Equiv.sum_comp,← two_mul,← Nat.cast_sum,spread] at q
  exact q

end Direct.Compare
