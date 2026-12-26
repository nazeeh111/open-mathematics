import Prophet58.SkewTime
import Prophet58.SkewSpace
import Prophet58.SkewMoments

/-! Keep the new signed coefficient fixed in both Taylor comparisons.
The linear difference at the initial position is then exact. -/
namespace Prophet58.Skew
noncomputable section
open Real Bulk.Normal Heat

def jet (r x b z d l : ℝ) :=
  account r b z (point (x/r)) (Heat.phi r x) (Heat.slope r x)
    (bend r x) (d3 r x) (d4 r x) d l

def report (r x b z p c g u : ℝ) :=
  mean p c g u r b z (Heat.phi r x) (Heat.slope r x) (bend r x) (d3 r x) (d4 r x)

variable {v l b z : ℝ}

set_option maxHeartbeats 800000 in
theorem one_step (hl : 0 ≤ l) (hu : l ≤ (1/25)^2) (h : floorV ≤ v-l)
    (hb : |b-z*l| ≤ (√(v-l))^3/27) (x d : ℝ) :
    potential (√(v-l)) (b-z*l) (x+d) ≤ potential (√v) b x + jet (√v) x b z d l := by
  have p : 0 < v := by linarith only [hl,(segment hu h).1]
  have a := temporal hl hu h hb (x+d)
  have q : |b-z*l| ≤ (√v)^3/27 :=
    hb.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (sqrt_le_sqrt (sub_le_self _ hl)) 3)
      (by norm_num))
  have u := spatial (sqrt_pos.mpr p) q x d
  have w := mul_le_mul_of_nonneg_left (density_step (sqrt_pos.mpr p) q x d) hl
  unfold jet account main rem4
  simp only [potential,first,second,third] at a u w ⊢
  simp only [div_eq_mul_inv] at a u w ⊢
  linear_combination a+u+(1/2)*w

variable {p c g u : ℝ}

theorem both_steps (hp : 0 < p) (hq : p < 1) (hg : g ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 ≤ c) (hu : c*u^2 ≤ (1/25)^2)
    (h₀ : floorV ≤ v-ls p g c u) (h₁ : floorV ≤ v-lr p g c u)
    (b₀ : |b-z*ls p g c u| ≤ (√(v-ls p g c u))^3/27)
    (b₁ : |b-z*lr p g c u| ≤ (√(v-lr p g c u))^3/27) (x : ℝ) :
    mix p (potential (√(v-ls p g c u)) (b-z*ls p g c u) (x+ds p u))
      (potential (√(v-lr p g c u)) (b-z*lr p g c u) (x+dr p u)) ≤
      potential (√v) b x + (1-p)*u^2*report (√v) x b z p c g u := by
  obtain ⟨s,t⟩ := levels hp.le hq.le hg.1 hg.2 hc u
  have f := mix_mono hp.le hq.le
    (one_step s.1 (s.2.trans hu) h₀ b₀ x (ds p u))
    (one_step t.1 (t.2.trans hu) h₁ b₁ x (dr p u))
  refine f.trans_eq ?_
  unfold jet report
  rw [← account_mean p c g u (√v) b z (point (x/√v))]
  unfold mix
  ring

end
end Prophet58.Skew
