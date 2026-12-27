import Direct.BudgetSets

/-! An integer product estimate for the number of affordable subsets. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I : Type} [DecidableEq I]

/-- Integer version of the exponential generating function estimate:
choose an arbitrary positive base, and clear each denominator. -/
theorem total_sum {w : I → ℕ} (T : Finset I) (z : ℕ) :
    ∑ S ∈ T.powerset, z ^ (∑ i ∈ S, w i) =
      ∏ i ∈ T, (1 + z ^ w i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T e ih =>
    rw [sum_powerset_insert e, prod_insert e, ← ih, add_mul, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl (fun t m => ?_)
    have a : i ∉ t := fun h => e (mem_powerset.mp m h)
    rw [sum_insert a, pow_add]

theorem count_power (T : Finset I) (w : I → ℕ) (b z : ℕ)
    (pos : 1 ≤ z) :
    (sets T w b).card * z^(∑ i ∈ T, w i) ≤
       z^b * ∏ i ∈ T, (1 + z ^ w i) := by
  let f := fun S : Finset I => T \ S
  have sub : ∀ S ∈ sets T w b, S ⊆ T := fun S h => (in_sets.mp h).1
  have mem : ∀ S ∈ sets T w b, f S ∈ T.powerset :=
    fun _ _ => mem_powerset.mpr sdiff_subset
  have inj : Set.InjOn f ↑(sets T w b) := by
    intro X hx Y hy eq
    have x : T \ f X = X := Finset.sdiff_sdiff_eq_self (sub X hx)
    have y : T \ f Y = Y := Finset.sdiff_sdiff_eq_self (sub Y hy)
    rw [eq,y] at x
    exact x.symm
  rw [← total_sum]
  calc
    _ = ∑ _S ∈ sets T w b, z^(∑ i ∈ T, w i) := by simp
    _ ≤ ∑ S ∈ sets T w b, z^b * z^(∑ i ∈ f S, w i) := by
      refine sum_le_sum (fun S h => ?_)
      rw [← pow_add]
      have e : (∑ i ∈ f S, w i) + (∑ i ∈ S, w i) = ∑ i ∈ T, w i :=
        sum_sdiff (sub S h)
      exact Nat.pow_le_pow_right pos (by have := (in_sets.mp h).2; omega)
    _ = z^b * ∑ X ∈ (sets T w b).image f, z^(∑ i ∈ X, w i) := by
      rw [sum_image inj, mul_sum]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum_of_subset
      intro X h
      obtain ⟨S,m,rfl⟩ := mem_image.mp h
      exact mem S m

end Direct.Budget
