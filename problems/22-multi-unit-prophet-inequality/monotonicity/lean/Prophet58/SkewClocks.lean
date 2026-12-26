import Prophet58.SkewArea
import Prophet58.SkewSafety

/-! Budgets for both signs of the third moment, maintained separately
on each branch of every legal transition. -/
namespace Prophet58.Skew
noncomputable section
open Bulk Set

def covered (m : ℕ) (c b y v a : ℝ) :=
  ∀ s : ℝ, s=1 ∨ s= -1 →
    b*slack m c s (rootAt m y) ≤ v-floorV+s*a

variable {m : ℕ} {c b y x w v a h l g : ℝ}

theorem covered.safe_at (hc : 0 < c) (hu : c ≤ 1) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hy' : y ≤ (m:ℝ)+2) (f : covered m c b y v a) : safe v a := by
  obtain ⟨t,ht,ey,_⟩ := Pair.chart _ hy hy'
  change y=takeMass m t at ey
  have hq (s : ℝ) (hs : s=1 ∨ s= -1) : 0 ≤ v-floorV+s*a := by
    have z := f s hs
    rw [ey,Bulk.inverse m ht.1] at z
    exact (mul_nonneg hb (slack_nn m hc hu hs ht)).trans z
  have i := hq 1 (Or.inl rfl)
  have j := hq (-1) (Or.inr rfl)
  unfold safe
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith only [i,j]

theorem clock_segment (hc : 0 < c) (hu : c ≤ 1) (hs : s=1 ∨ s= -1)
    (hx : 0 ≤ x) (hw : x ≤ w) (hy : w ≤ y) (hy' : y ≤ (m:ℝ)+2)
    (hd : y-x ≤ 1) (eg : g=1+feedback m w-w) :
    (y-x)/((m:ℝ)+2)*mass c s g + slack m c s (rootAt m x) ≤
      slack m c s (rootAt m y) := by
  have z := hw.trans hy
  obtain ⟨u,p,ex,_⟩ := Pair.chart _ hx (z.trans hy')
  obtain ⟨t,q,ew,fw⟩ := Pair.chart _ (hx.trans hw) (hy.trans hy')
  obtain ⟨r,d,ey,_⟩ := Pair.chart _ (hx.trans z) hy'
  change x=takeMass m u at ex
  change y=takeMass m r at ey
  change w=takeMass m t at ew
  rw [ex,ew] at hw
  rw [ew,ey] at hy
  have j : (y-x)/((m:ℝ)+2) = r^(m+1)-u^(m+1) := by
    rw [ex,ey,takeMass,takeMass,← mul_sub,mul_div_cancel_left₀ _ (by positivity)]
  have o : r^(m+1)-u^(m+1) ≤ 1/((m:ℝ)+2) :=
    j.ge.trans (div_le_div_of_nonneg_right hd (by positivity))
  rw [j,eg,fw,ew,ex,ey,Bulk.inverse m p.1,Bulk.inverse m d.1]
  exact local_slack m hc hu hs p d q (take_inc m q.1 hw) (take_inc m d.1 hy) o

theorem covered.advance (hc : 0 < c) (hu : c ≤ 1) (hb : 0 ≤ b)
    (he : b/((m:ℝ)+2)=c*h^2) (hx : 0 ≤ x)
    (hw : x ≤ w) (hy : w ≤ y) (hy' : y ≤ (m:ℝ)+2)
    (hd : y-x ≤ 1) (eg : g=1+feedback m w-w)
    (el : l=c*(h*g)^2*(y-x)) (f : covered m c b y v a) :
    covered m c b x (v-l) (a-signed c g*l) := by
  intro s hs
  have u := mul_le_mul_of_nonneg_left (clock_segment hc hu hs hx hw hy hy' hd eg) hb
  have z : b*((y-x)/((m:ℝ)+2)*mass c s g) = l+s*(signed c g*l) := by
    rw [show b*((y-x)/((m:ℝ)+2)*mass c s g) =
      b/((m:ℝ)+2)*((y-x)*mass c s g) by ring,he,el,mass]
    ring
  rw [mul_add,z] at u
  linarith only [u,f s hs]

theorem area_small (m : ℕ) : area m 1 ≤ 7/54+1/(5*((m:ℝ)+2)) := by
  have q : 0 ≤ (2880:ℝ)+7032*m+5577*(m:ℝ)^2+1431*(m:ℝ)^3 := by positivity
  rw [area_one,div_add_div _ _ (by norm_num : (54:ℝ) ≠ 0)
    (by positivity : 5*((m:ℝ)+2) ≠ 0),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [q]

theorem start (m : ℕ) (c : ℝ) (hb : 0 ≤ b) :
    ∃ v a : ℝ, covered m c b ((m:ℝ)+2) v a ∧
      v ≤ floorV+b*(7/54+11/5*(1/((m:ℝ)+2))) := by
  let P := b*slack m c 1 1
  let Q := b*slack m c (-1) 1
  have o := Bulk.inverse m zero_le_one
  simp [takeMass] at o
  refine ⟨floorV+(P+Q)/2,(P-Q)/2,?_,?_⟩
  · intro s hs
    rw [o]
    rcases hs with rfl|rfl <;> unfold P Q <;> apply le_of_eq <;> ring
  have j : jump m 1 = 0 := by simp [jump,passMass,takeMass];ring
  have k : P+Q = b*(2*area m 1 + 4*(1/((m:ℝ)+2))) := by
    unfold P Q slack
    rw [j,show ruler c 1 0=0 by simp [ruler],show ruler c (-1) 0=0 by simp [ruler],
      ← total]
    ring
  rw [k]
  have a := mul_le_mul_of_nonneg_left (area_small m) hb
  rw [div_mul_eq_div_div] at a
  simp only [div_eq_mul_inv] at a ⊢
  linarith only [a]

end
end Prophet58.Skew
