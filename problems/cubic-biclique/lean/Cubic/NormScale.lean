import Cubic.Facts

/-! Scaling identities for cubic graphs and the complete bipartite benchmark. -/

noncomputable section

namespace Cubic

open Finset

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
variable {E : Edges V} {H W : Matrix S S ℝ} {c : ℝ} {a : S → ℝ}

/-- The two endpoint factors contributed by each interaction assemble into a
cube at every vertex, with one scalar factor per edge. -/
theorem Z_scale (he : E.Simple) (h3 : E.CubicGraph)
    (hs : ∀ i j, H i j = c * a i * a j * W i j) :
    Z E H = c ^ E.card * part E W (fun _ i => a i ^ 3) := by
  unfold Z part
  rw [Finset.mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have hprod := Edges.prod_ends he (fun v => a (f v))
  have hdeg (v : V) : E.deg v = 3 := h3 v
  simp only [hdeg] at hprod
  have hf (e : V × V) : H (f e.1) (f e.2) =
      c * (a (f e.1) * a (f e.2)) * W (f e.1) (f e.2) := by
    rw [hs, mul_assoc c (a (f e.1)) (a (f e.2))]
  simp only [hf, prod_const_one, one_mul]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, hprod]
  ring

/-- The K₃,₃ factor has nine edges, with each spin weight appearing cubed. -/
theorem K_scale (hs : ∀ i j, H i j = c * a i * a j * W i j) :
    bic H (fun _ => 1) (fun _ => 1) 3 3 = c ^ 9 * K W (fun i => a i ^ 3) := by
  unfold K bic
  rw [Finset.mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have hf (y : S) : ∏ i, H (f i) y =
      c ^ 3 * (∏ i, a (f i)) * (a y ^ 3 * ∏ i, W (f i) y) := by
    simp only [hs, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    ring
  simp only [prod_const_one, one_mul, hf]
  rw [← Finset.mul_sum, Finset.prod_pow]
  ring

end Cubic
