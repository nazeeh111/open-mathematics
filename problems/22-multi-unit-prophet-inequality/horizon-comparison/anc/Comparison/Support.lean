import Prophet58.ChannelDensity
import Prophet58.ChannelCurve
import Prophet58.PairJump

/-!
Upper bounds for the price of deleting a pass.

A test uses a *single* supporting line at both endpoints of a proposed
jump. Its point of tangency may depend on the region, the current
number of passes and the spatial position. The tests do not use the
probability of a selection in the unknown calibrated tree.
-/
namespace Prophet58.Support
noncomputable section
open Channel Set

set_option maxHeartbeats 1200000

/-- A lower support at every point. No smoothness is needed. -/
def Supported (V : ℝ → ℝ) : Prop :=
  ∀ x, ∃ s, ∀ y, V x + (y-x)*s ≤ V y

theorem spline {v : Profile} (a : Bent v) : Supported (heightAt v) :=
  fun x => ⟨slopeAt v x,a.support x⟩

variable {K M x z g p u v A B μ q r s h : ℝ} {V U : ℝ → ℝ} {j k m : ℕ}

/-- A longer jump can be used in place of the actual jump. The omitted
part is nonnegative by the two support inequalities at the inside
points. The weights can be zero and the endpoints can coincide. -/
theorem extend (a : Supported V) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hg : 0 ≤ g) (hz : g ≤ z) :
    p*V (x-g) - V (x-p*g) ≤ p*V (x-z) - V (x-p*z) := by
  let D := z-p*g
  have h1 : 0 ≤ g-p*g := sub_nonneg.mpr (mul_le_of_le_one_left hg hu)
  have h2 : 0 ≤ z-g := sub_nonneg.mpr hz
  have h3 : 0 ≤ p*z-p*g := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hz hp)
  have h4 : 0 ≤ z-p*z :=
    sub_nonneg.mpr (mul_le_of_le_one_left (hg.trans hz) hu)
  rcases (show 0 ≤ D by unfold D; linarith only [h1,h2]).eq_or_lt with b|b
  · unfold D at b
    rw [show z = g by linarith only [h1,h2,b]]
  apply le_of_mul_le_mul_left _ b
  obtain ⟨r,hr⟩ := a (x-g)
  obtain ⟨s,hs⟩ := a (x-p*z)
  have l : D*V (x-g) ≤ (g-p*g)*V (x-z)+(z-g)*V (x-p*g) := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (hr (x-z)) h1,
      mul_le_mul_of_nonneg_left (hr (x-p*g)) h2]
  have t : D*V (x-p*z) ≤ (p*z-p*g)*V (x-z)+(z-p*z)*V (x-p*g) := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (hs (x-z)) h3,
      mul_le_mul_of_nonneg_left (hs (x-p*g)) h4]
  unfold D at l t ⊢
  linarith only [mul_le_mul_of_nonneg_left l hp,t]

/-- Evaluate a supporting line at both prospective children. The line
has value A at the pass location and slope s. -/
def Test (K M μ : ℝ) (j : ℕ) (U V : ℝ → ℝ) (x z : ℝ) : Prop :=
  ∃ A s : ℝ, (∀ t, A + (t-x)*s ≤ V t) ∧
    ∀ l : ℝ, 0 ≤ l →
      M*(U x - A) + l*K*(V (x-z) - (A-z*s)) ≤ μ*l^(j+1)

def factor (K M μ : ℝ) (j : ℕ) := μ/M*(M/K)^(j+1)

/-- Both moves use the same incoming point, even when their continuation
values came from different parts of the comparison. -/
theorem Test.move (test : Test K M μ j U V x z) (a : Supported V)
    (hk : 0 < K) (hm : 0 < M) (hp : 0 < p) (hu : p < 1)
    (hg : 0 ≤ g) (hz : g ≤ z) :
    mix p (V (x-g)) (U x) ≤ V (x-p*g) + factor K M μ j * pay j p := by
  obtain ⟨A,s,hs,H⟩ := test
  have he := sub_pos.mpr hu
  have hm' : 0 < (1-p)/M := div_pos he hm
  have w := mul_le_mul_of_nonneg_left (H (M/K*odds p)
    (by unfold odds; positivity)) hm'.le
  have c : (1-p)/M * (M/K*odds p*K) = p := by
    unfold odds
    field_simp
    ring
  have b : (1-p)/M * (μ*(M/K*odds p)^(j+1)) = factor K M μ j * pay j p := by
    rw [factor,pay,mul_pow]
    ring
  rw [b,mul_add,← mul_assoc,div_mul_cancel₀ _ hm.ne',← mul_assoc _ (M/K*odds p*K),c] at w
  have v := hs (x-p*z)
  have u := extend (x:=x) a hp.le hu.le hg hz
  unfold mix
  linarith only [u,v,w]

/-- Each test can choose its own supporting point, which may be anywhere
on the real line. -/
theorem on_spline {a b : Profile} (hb : Bent b)
    (q : ℝ) (h : ∀ l : ℝ, 0 ≤ l →
      M * (heightAt a x - (heightAt b q + (x-q)*slopeAt b q)) +
      l*K*(heightAt b (x-z) - (heightAt b q + (x-z-q)*slopeAt b q)) ≤ μ*l^(j+1)) :
    Test K M μ j (heightAt a) (heightAt b) x z := by
  refine ⟨heightAt b q + (x-q)*slopeAt b q,slopeAt b q,fun t => ?_,fun l hl => ?_⟩
  · linarith only [hb.support q t]
  · linarith only [h l hl]

end
end Prophet58.Support

