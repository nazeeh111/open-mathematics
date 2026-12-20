import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-!
A conditional inversion theorem for the finite system, after scaling
its leading scalar to one. S is minus the normalized truncated shift,
E the remaining error. The analytic hypotheses on S and E are supplied
in the paper.
-/
namespace Balance.Inversion
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (S E : Module.End ℝ X) (K : ℝ)

theorem telescoping
    (power : ∀ (j : ℕ) (x : X), ‖(S^j) x‖ ≤ K * (1/2)^j * ‖x‖)
    (n : ℕ) (x : X) :
    ‖x - (S^n) x‖ ≤ 2 * K * (1-(1/2)^n) * ‖x-S x‖ := by
  induction n with
  | zero => simp
  | succ i ih =>
    have eq : x - (S^(i+1)) x = (x - (S^i) x) + (S^i) (x-S x) := by
      rw [pow_succ, Module.End.mul_apply, map_sub, sub_add_sub_cancel]
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ih (power i (x-S x))).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem stability {L : ℕ} (hK : 0 ≤ K) (nil : S^L = 0)
    (power : ∀ (j : ℕ) (x : X), ‖(S^j) x‖ ≤ K * (1/2)^j * ‖x‖)
    (small : ∀ x : X, 4 * K * ‖E x‖ ≤ ‖x‖)
    (x : X) :
    ‖x‖ ≤ 4 * K * ‖(1-S+E) x‖ := by
  have h := telescoping S K power L x
  rw [nil, LinearMap.zero_apply, sub_zero] at h
  have h1 : ‖x‖ ≤ 2*K*‖x-S x‖ := by
    refine h.trans ?_
    have hp : 0 ≤ 2*K*(1/2 : ℝ)^L * ‖x-S x‖ := by positivity
    linarith
  have ht := norm_sub_le ((1-S+E) x) (E x)
  have he : (1-S+E) x - E x = x-S x := by simp
  rw [he] at ht
  have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*K by positivity)
  linarith [small x]

variable [FiniteDimensional ℝ X]

theorem invert_system {L : ℕ} (hK : 0 ≤ K) (nil : S^L = 0)
    (power : ∀ (j : ℕ) (x : X), ‖(S^j) x‖ ≤ K * (1/2)^j * ‖x‖)
    (small : ∀ x : X, 4 * K * ‖E x‖ ≤ ‖x‖) (y : X) :
    ∃ x : X, (1-S+E) x = y ∧ ‖x‖ ≤ 4*K*‖y‖ := by
  have bnd := stability S E K hK nil power small
  have inj : Function.Injective (1-S+E : Module.End ℝ X) := by
    intro x z hxz
    have h := bnd (x-z)
    rw [map_sub, hxz, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp inj) y
  exact ⟨x,hx,hx ▸ bnd x⟩

end
end Balance.Inversion
