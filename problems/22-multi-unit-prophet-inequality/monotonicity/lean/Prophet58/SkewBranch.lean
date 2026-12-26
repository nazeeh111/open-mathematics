import Prophet58.SkewClocks
import Prophet58.SkewBill

/-! Propagate the two budgets with a single incoming pair of parameters.
The same incoming state is used for both continuation values. -/
namespace Prophet58.Skew
noncomputable section
open Real Heat

variable {m b : ℕ} {p y w z c v A a h s : ℝ}

def allowed (m : ℕ) (a h y v A : ℝ) :=
  covered m (a*multiplier a h) (multiplier a h) y v A

def estimate (b : ℕ) (a h y v A : ℝ) :=
  value h (a*multiplier a h) v A (h*(y-b))

theorem end_bound (ha : 0 < a) (hb : a < 1) (hh : 0 < h) (hu : h ≤ 1/25)
    (hy : 0 ≤ y) (hy' : y ≤ (m:ℝ)+2) (u : allowed m a h y v A) (b : ℕ) :
    0 ≤ estimate b a h y v A ∧ h*(y-b) ≤ estimate b a h y v A := by
  obtain ⟨lo,_,la,ua⟩ := rates ha hb hh hu
  have t := covered.safe_at (ha.trans_le la) ua (zero_le_one.trans lo) hy hy' u
  exact max_le_iff.mp (majorize hh hu (ha.le.trans la) t (h*(y-b)))

set_option maxHeartbeats 1300000 in
theorem branch (ha : 0 < a) (hb : a < 1) (hh : 0 < h) (hu : h ≤ 1/25)
    (hm : 1/(m+2:ℝ)=a*h^2) (hs : s=a*(1-a)*h)
    (hp : 0 < p) (hq : p < 1)
    (hw : 0 ≤ w) (hw' : w ≤ (m:ℝ)+2) (hz : z=feedback m w)
    (hy : y=req p w z) (hy' : y ≤ (m:ℝ)+2) (b : ℕ)
    (r : allowed m a h y v A) :
    ∃ v₁ A₁ v₂ A₂, allowed m a h w v₁ A₁ ∧ allowed m a h z v₂ A₂ ∧
      mix p (estimate (b+1) a h w v₁ A₁) (estimate b a h z v₂ A₂) ≤
        estimate (b+1) a h y v A + fee a h s p := by
  let c := a*multiplier a h
  let g := 1+z-w
  obtain ⟨d,hd,ew,ez⟩ := Pair.chart _ hw hw'
  have ez' := hz.trans ez
  have g0 : 0 ≤ g ∧ g ≤ 1 := by
    unfold g
    rw [ew,ez']
    exact Bulk.jump_range m hd
  have z0 : 0 ≤ z ∧ z ≤ (m:ℝ)+2 := by
    have k := pass_range m hd
    rw [ez']
    exact ⟨k.1,k.2.trans (by linarith)⟩
  have e : y-w=(1-p)*g := by rw [hy,req_left];unfold g;ring
  have f : y-z=1-p*g := by rw [hy,req_right];unfold g;ring
  have u : w ≤ y := sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hq.le) g0.1).trans e.ge)
  have l : z ≤ w := by have q := g0.2;unfold g at q;linarith only [q]
  have up : y-w ≤ 1 := by
    linarith only [e,mul_le_of_le_one_left g0.1 (by linarith only [hp] : 1-p ≤ 1),g0.2]
  have uz : y-z ≤ 1 := by linarith only [f,mul_nonneg hp.le g0.1]
  obtain ⟨lo,_,la,ua⟩ := rates ha hb hh hu
  have hc := ha.trans_le la
  have q := zero_le_one.trans lo
  have rate : multiplier a h/((m:ℝ)+2)=c*h^2 := by
    rw [← mul_one_div,hm]
    unfold c
    ring
  have eq : g=1+feedback m w-w := by rw [← hz]
  have i := covered.advance (l:=ls p g c (h*g)) hc ua q rate hw le_rfl u hy' up eq
    (by rw [e]; exact rfl) r
  have j := covered.advance (l:=lr p g c (h*g)) hc ua q rate z0.1 l u hy' uz eq
    (by rw [f]; exact rfl) r
  refine ⟨_,_,_,_,i,j,?_⟩
  let x := h*(y-((b:ℝ)+1))
  have main := local_comparison hp hq g0 hh hu hc ua la
    (show c=a+12/5*s by unfold c multiplier;rw [hs];ring)
    (covered.safe_at hc ua q (hw.trans u) hy' r)
    (covered.safe_at hc ua q hw hw' i) (covered.safe_at hc ua q z0.1 z0.2 j) x
  have l₁ : x+ds p (h*g)=h*(w-((b:ℝ)+1)) := by
    unfold x ds
    linarith only [congrArg (fun v => h*v) e]
  have l₂ : x+dr p (h*g)=h*(z-b) := by
    unfold x dr
    linarith only [congrArg (fun v => h*v) f]
  rw [l₁,l₂] at main
  simpa only [estimate,Nat.cast_succ,x,c] using main

end
end Prophet58.Skew
