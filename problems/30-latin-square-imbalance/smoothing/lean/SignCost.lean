import RatioLayout

/-!
Linearization for every multiplier and every proposed sign on its
directed edges. Each possible change of order contributes at most
four times the maximum displacement to the error.
-/
namespace Balance.Smoothing
open Finset
noncomputable section

lemma edge_error (x y a b σ R : ℤ)
    (hs : σ = 1 ∨ σ = -1)
    (h : |a-x| ≤ R) (h' : |b-y| ≤ R) :
    |(|a-b| - |x-y|) - σ * ((a-x)-(b-y))| ≤ 4 * R := by
  rcases hs with rfl|rfl
  · rw [one_mul]
    simp only [abs_eq_max_neg] at *
    omega
  · rw [neg_one_mul]
    simp only [abs_eq_max_neg] at *
    omega

lemma exact_edge (x y a b σ : ℤ)
    (h : |x-y| = σ * (x-y)) (h' : |a-b| = σ * (a-b)) :
    (|a-b| - |x-y|) - σ * ((a-x)-(b-y)) = 0 := by
  rw [h, h']
  ring

variable {G : Type} [Group G] [Fintype G] {n : ℕ}

def disp (Q P : G ≃ Fin n) (x : G) : ℤ :=
  ((P x).val : ℤ) - (Q x).val

def change (Q P : G ≃ Fin n) (c : G) (σ : G → ℤ) :=
  ∑ x, σ x * (disp Q P x - disp Q P (c*x))

theorem symmetrize (Q P : G ≃ Fin n) (c : G) (σ : G → ℤ) :
    change Q P c σ =
    ∑ x, disp Q P x * (σ x - σ (c⁻¹ * x)) := by
  have rev : (∑ x, disp Q P x * σ (c⁻¹ * x)) =
             ∑ x, σ x * disp Q P (c * x) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft c)
      (fun x => disp Q P x * σ (c⁻¹ * x))]
    apply sum_congr rfl
    intro x _
    change disp Q P (c*x) * σ (c⁻¹ * (c*x)) = _
    rw [inv_mul_cancel_left, mul_comm]
  simp only [change, mul_sub, sum_sub_distrib, rev]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The two sign conditions need only hold away from the set of
possible crossings. The multiplier, the signs and the set are arbitrary. -/
theorem linearization [DecidableEq G] (Q P : G ≃ Fin n) (c : G) (σ : G → ℤ)
    (bad : Finset G) (R : ℤ) (h : ∀ x, |disp Q P x| ≤ R)
    (hs : ∀ x, σ x = 1 ∨ σ x = -1)
    (hQ : ∀ x, x ∉ bad →
      |((Q x).val : ℤ) - (Q (c*x)).val| =
        σ x * (((Q x).val : ℤ) - (Q (c*x)).val))
    (hP : ∀ x, x ∉ bad →
      |((P x).val : ℤ) - (P (c*x)).val| =
        σ x * (((P x).val : ℤ) - (P (c*x)).val)) :
    |cost P c - cost Q c - change Q P c σ| ≤
       (bad.card : ℤ) * (4 * R) := by
  let residual (x : G) :=
    (|((P x).val : ℤ) - (P (c*x)).val| - |((Q x).val : ℤ) - (Q (c*x)).val|) -
      σ x * (disp Q P x - disp Q P (c*x))
  have reduce : cost P c - cost Q c - change Q P c σ =
      ∑ x ∈ bad, residual x := by
    unfold cost change
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    symm
    apply sum_subset (subset_univ bad)
    intro x _ hx
    exact exact_edge _ _ _ _ _ (hQ x hx) (hP x hx)
  rw [reduce]
  calc
    _ ≤ ∑ x ∈ bad, |residual x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ bad, 4 * R := by
      apply sum_le_sum
      intro x _
      exact edge_error _ _ _ _ _ R (hs x) (h x) (h (c*x))
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end
end Balance.Smoothing
