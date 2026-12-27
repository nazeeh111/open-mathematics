import Lag.Variance
import Lag.Roots
import Lag.Walk
import Prophet58.CoinCost

/-! A bound at the integer mean M minus one.
The saving in the deviation estimate absorbs the endpoint
term in the integral of the squared jump. -/
namespace Prophet58.Lag.Mesh
noncomputable section
open Coin
set_option maxHeartbeats 750000

variable {m : ℕ} (G : Mesh m) {cap : ℝ} {T : Tree} {u : ℝ}

theorem root_variance (h : 13 ≤ m+2) :
    G.var ((m:ℝ)+1)-saving ≤ factor G.q*(7/54*((m:ℝ)+2))+G.q := by
  have t := G.cost_variance (by positivity : 0 ≤ (m:ℝ)+1) (by linarith)
  have p := G.hp
  have r : 0 ≤ factor G.q := add_nonneg (sub_nonneg.mpr G.hu.le) (by positivity)
  have l : factor G.q ≤ 1 := by
    unfold factor
    linarith only [p,mul_le_of_le_one_right p.le G.hu.le]
  have s := mul_le_mul_of_nonneg_left (area_bound h) r
  have a := mul_le_of_le_one_left (show 0 ≤ saving by unfold saving;norm_num) l
  linarith only [t,s,a]

theorem price_bound (fta : ∀ f : Polynomial ℂ, 0 < f.degree →
    ∃ z : ℂ, Polynomial.IsRoot f z)
    (h : 13 ≤ m+2) (hu : 0 < u)
    (hs : coeff^2*saving ≤ u^2)
    (hv : coeff^2*(factor G.q*(7/54*((m:ℝ)+2))+G.q) ≤ u^2) :
    G.price (m+1) ((m:ℝ)+1) ≤ u := by
  obtain ⟨a,b⟩ := G.moments (by positivity : 0 ≤ (m:ℝ)+1) (by linarith)
  have c := G.real_roots (by positivity : 0 ≤ (m:ℝ)+1) (by linarith)
  obtain ⟨n,p,hp,f⟩ := recurse fta a c
  have v := G.root_variance h
  unfold var at v
  unfold price
  rw [f] at b v ⊢
  have d := bernoulli_line hs hp
    (show drift (coins (Finset.range n) p) = ((m+1:ℕ):ℝ) by push_cast; exact b)
  push_cast at d
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) hu)
  linarith only [d,hv,mul_le_mul_of_nonneg_left v (sq_nonneg coeff)]

theorem deletion (fta : ∀ f : Polynomial ℂ, 0 < f.degree →
    ∃ z : ℂ, Polynomial.IsRoot f z)
    (h : 13 ≤ m+2) (hu : 0 < u)
    (hs : coeff^2*saving ≤ u^2)
    (hv : coeff^2*(factor G.q*(7/54*((m:ℝ)+2))+G.q) ≤ u^2)
    (hc : cap ≤ 1-G.q)
    (v : Valid (m+2) cap (feedback m) (m+2) (m+2) T) :
    cost (m+2) T ≤ u :=
  (G.leave hc v rfl (by omega)).trans (G.price_bound fta h hu hs hv)

end
end Prophet58.Lag.Mesh
