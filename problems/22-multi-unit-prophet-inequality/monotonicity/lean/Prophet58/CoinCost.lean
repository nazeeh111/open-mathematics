import Prophet58.CoinWalk
import Prophet58.CoinVariance
import Prophet58.CoinPremium

/-! The bound for any finite decision tree follows by sending the grid
spacing to zero. The only external input in this module is polynomial
root existence, supplied by Mathlib in the application. -/
namespace Prophet58.Coin
noncomputable section
open Real

variable {m : ℕ} {cap : ℝ} {T : Tree}

def radius (m : ℕ) := coeff*√(7/54*((m:ℝ)+2))

theorem radius_eq (m : ℕ) :
    radius m ^ 2 = coeff^2*(7/54*((m:ℝ)+2)) := by
  rw [radius,mul_pow,sq_sqrt (by positivity)]

theorem radius_pos (m : ℕ) : 0 < radius m := by unfold radius coeff; positivity

theorem radius_big (m : ℕ) : coeff^2*saving ≤ radius m ^ 2 := by
  rw [radius_eq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold saving
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem area_bound (h : 13 ≤ m+2) :
    ((m:ℝ)+2)*Bulk.area m 1 ≤ 7/54*((m:ℝ)+2)+saving := by
  have t : 0 ≤ (m:ℝ)-11 :=
    sub_nonneg.mpr (by exact_mod_cast (show 11 ≤ m by omega))
  have u : 0 ≤ 471900+10886202*((m:ℝ)-11)+1733550*((m:ℝ)-11)^2+
      69228*((m:ℝ)-11)^3 := by positivity
  rw [Bulk.area_one,saving,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [u]

theorem Grid.price (G : Grid m) (hm : 13 ≤ m+2)
    (e : split (G.pgf G.N)) :
    2*radius m*G.premium (m+2) G.N ≤
      2*radius m^2 + coeff^2*(G.δ*((m:ℝ)+2)) := by
  have v := G.terminal_variance
  have d := (G.moments (le_refl G.N)).2
  rw [Grid.x_top] at d
  unfold Grid.premium
  obtain ⟨n,p,hp,f⟩ := e
  rw [f] at d v ⊢
  have u := bernoulli_line (radius_big m) hp
    (show drift (coins (Finset.range n) p) = ((m+2:ℕ):ℝ) by push_cast;exact d)
  push_cast at u
  have b := (v.trans (add_le_add (area_bound hm) le_rfl))
  linarith only [u,radius_eq m,mul_le_mul_of_nonneg_left b (sq_nonneg coeff)]

theorem vanishing {a b : ℝ} (hb : 0 < b) (H : ∀ n : ℕ, 0 < n → a ≤ b*(1/n)) :
    a ≤ 0 := by
  by_contra! f
  obtain ⟨n,h⟩ := exists_nat_gt (b/a)
  have p : 0 < (n:ℝ) := (div_pos hb f).trans h
  have v := H n (Nat.cast_pos.mp p)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ p] at v
  rw [div_lt_iff₀ f] at h
  linarith only [v,h]

theorem cost_bound (fta : ∀ f : Polynomial ℂ, 0 < f.degree →
    ∃ z : ℂ, Polynomial.IsRoot f z)
    (hm : 13 ≤ m+2) (v : Valid (m+2) cap (feedback m) (m+2) (m+2) T) :
    cost (m+2) T ≤ radius m := by
  have p := radius_pos m
  have h : 2*radius m*(cost (m+2) T-radius m) ≤ 0 := by
    apply vanishing (b := (2*radius m+coeff^2)*((m:ℝ)+2)) (by positivity)
    intro R hR
    obtain ⟨G,e⟩ := grid_exists m hR
    have d := recurse fta (G.moments (le_refl G.N)).1 (G.real_roots le_rfl)
    have a := G.price hm d
    have b := mul_le_mul_of_nonneg_left (G.end_bound v) (by positivity : 0 ≤ 2*radius m)
    rw [← e]
    linarith only [a,b]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (by positivity))

end
end Prophet58.Coin
