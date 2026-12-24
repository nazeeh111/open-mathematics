import Cubic.Account
import Cubic.Facts
import Cubic.NormScale

/-! Transport the inductive bound to counting measure on the original spin model. -/

noncomputable section

namespace Cubic

open Finset

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
variable {E : Edges V} {μ : S → ℝ} {H W : Matrix S S ℝ} {κ : Price S} {η : ℝ}

namespace Normalization

private lemma edge_exponents (he : E.Simple) (h3 : E.CubicGraph) :
    E.card * 6 = 9 * Fintype.card V := by
  have hdeg (v : V) : E.deg v = 3 := h3 v
  have h := Edges.handshake he
  simp only [hdeg, sum_const, card_univ, smul_eq_mul] at h
  omega

end Normalization

/-- For a cubic graph with common spin law, all edge prices are the same
and there are no isolated vertices. -/
theorem cubic_of_bound (h : Normal W μ) (he : E.Simple) (h3 : E.CubicGraph)
    (h9 : (κ μ μ 3 3) ^ 9 = K W μ)
    (hb : part E W (fun _ => μ) ≤ η * bound κ E (fun _ => μ)) :
    (part E W (fun _ => μ)) ^ 6 ≤ η ^ 6 * (K W μ) ^ Fintype.card V := by
  have hdeg (v : V) : E.deg v = 3 := h3 v
  have hbound : bound κ E (fun _ => μ) = (κ μ μ 3 3) ^ E.card := by
    simp [bound, isoFee, edgeFee, hdeg]
  have hpart : 0 ≤ part E W (fun _ => μ) :=
    sum_nonneg fun f _ => mul_nonneg
      (prod_nonneg fun v _ => h.mass (f v))
      (prod_nonneg fun _ _ => h.nonneg _ _)
  rw [hbound] at hb
  calc
    _ ≤ (η * (κ μ μ 3 3) ^ E.card) ^ 6 := pow_le_pow_left₀ hpart hb 6
    _ = _ := by rw [mul_pow, ← pow_mul _ E.card, Normalization.edge_exponents he h3, pow_mul, h9]

/-- Apply the normalization simultaneously to the graph and its K₃,₃
benchmark. The scalar factors match by the handshake identity. -/
theorem transport {a : S → ℝ} {c : ℝ} (he : E.Simple) (h3 : E.CubicGraph)
    (hc : 0 < c) (hs : ∀ i j, H i j = c * a i * a j * W i j)
    (hb : (part E W (fun _ i => a i ^ 3)) ^ 6 ≤
      η ^ 6 * (K W (fun i => a i ^ 3)) ^ Fintype.card V) :
    Z E H ^ 6 ≤ η ^ 6 * bic H (fun _ => 1) (fun _ => 1) 3 3 ^ Fintype.card V := by
  have heq : (c ^ E.card) ^ 6 = (c ^ 9) ^ Fintype.card V := by
    rw [← pow_mul, Normalization.edge_exponents he h3, pow_mul]
  rw [Z_scale he h3 hs, K_scale hs, mul_pow, mul_pow, heq, mul_left_comm (η ^ 6)]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg (pow_nonneg hc.le _) _)

end Cubic
