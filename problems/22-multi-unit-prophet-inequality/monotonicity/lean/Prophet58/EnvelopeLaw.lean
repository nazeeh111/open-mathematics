import Prophet58.MatchLaw
import Prophet58.LayerPay

/-! Symmetric test laws on zero, one and two. A Bellman upper bound
uses that the last observation has no option value. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Match Set MeasureTheory Filter Threshold

structure Mass where
  c : ℝ
  pos : 0 < c
  small : c < 1-c

namespace Mass

variable (d : Mass)

def offer : Offer :=
  ⟨1-d.c,d.c,1,d.pos,d.small,by linarith only [d.pos],zero_lt_one⟩

def law : Law := d.offer.law

theorem mean_one : mean d.law = 1 := by
  rw [law,d.offer.moment]
  unfold offer
  simp only
  ring

theorem high (n j : ℕ) :
    online d.law (n+1) j ≤ (j:ℝ)+n*d.c := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [online]
    | succ j =>
      rw [online_full _ _ _ (by omega),d.mean_one]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) j]
  | succ n ih =>
    cases j with
    | zero =>
      have h := d.pos
      simp only [online,Nat.cast_zero,zero_add]
      positivity
    | succ j =>
      let A := d.offer.value (n+1) j
      let B := d.offer.value (n+1) (j+1)
      let T := (j:ℝ)+1+n*d.c
      have ha : 1+A ≤ T := by
        have e : A ≤ (j:ℝ)+n*d.c := ih j
        unfold T
        linarith only [e]
      have hb : B ≤ T := by
        simpa only [Nat.cast_succ] using ih (j+1)
      have r₁ := mul_le_mul_of_nonneg_left
        (max_le (show A ≤ T by linarith only [ha]) hb) d.pos.le
      have r₂ := mul_le_mul_of_nonneg_left
        (max_le ha hb) (sub_nonneg.mpr d.small.le)
      have r₃ := mul_le_mul_of_nonneg_left
        (max_le (show 1+1+A ≤ 1+T by linarith only [ha])
        (show B ≤ 1+T by linarith only [hb])) d.pos.le
      change d.offer.value (n+1+1) (j+1) ≤ _
      rw [d.offer.bellman]
      change d.c*max A B+(1-d.c-d.c)*max (1+A) B+
        (1-(1-d.c))*max (1+1+A) B ≤ _
      rw [Nat.cast_succ,Nat.cast_succ]
      unfold T at r₁ r₂ r₃
      linarith only [r₁,r₂,r₃]

theorem layers (n k : ℕ) :
    prophet d.law n k =
      Beta.capped (1-d.c) n k + Beta.capped d.c n k := by
  unfold prophet
  rw [← Ternary.areas]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  change 0 < t at ht
  rw [law,d.offer.freq_eq ht.le]
  have h : 1+d.offer.h=2 := by norm_num [offer]
  have v : 1-d.offer.s=d.c := by simp [offer]
  rw [h,v]
  change Beta.capped (if t < 1 then 1-d.c else if t < 2 then d.c else 0) n k = _
  by_cases u : t < 1
  · simp [indicator,u,ht,not_le.mpr u]
  by_cases r : t < 2
  · simp [indicator,u,r,le_of_not_gt u]
  simp [indicator,u,r,Ternary.zero_capped]

def curve (x : ℝ) := min x (1-d.c)+min x d.c

theorem curve_cont : Continuous d.curve := by
  unfold curve
  fun_prop

theorem exact_supply (k m : ℕ) :
    supply k m d.curve = prophet d.law (k+m+2) (k+1) := by
  have a : d.c ∈ unit := ⟨d.pos.le, by linarith only [d.small,d.pos]⟩
  have b : 1-d.c ∈ unit := ⟨d.pos.le.trans d.small.le,sub_le_self _ d.pos.le⟩
  change supply k m ((fun x => min x (1-d.c))+(fun x => min x d.c)) = _
  rw [d.layers,supply_add k m (f:=fun x => min x (1-d.c)) (g:=fun x => min x d.c)
    (by fun_prop) (by fun_prop), capped_mass _ _ b,capped_mass _ _ a]

theorem curve_eq {x : ℝ} (hx : x ∈ unit) :
    integrated d.law x = d.curve x := by
  rw [integrated,curve,← Ternary.areas]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  change 0 < t at ht
  rw [portion,max_eq_left hx.1,law,d.offer.freq_eq ht.le]
  have h : 1+d.offer.h=2 := by norm_num [offer]
  have v : 1-d.offer.s=d.c := by simp [offer]
  rw [h,v]
  change min x (if t < 1 then 1-d.c else if t < 2 then d.c else 0) = _
  by_cases u : t < 1
  · simp [indicator,u,ht,not_le.mpr u]
  by_cases r : t < 2
  · simp [indicator,u,r,le_of_not_gt u]
  simp [indicator,u,r,min_eq_right hx.1]

end Mass

theorem linear (k m : ℕ) : supply k m (fun x => x) = (k:ℝ)+1 := by
  have f : (fun x => Beta.dens k m x*x) = Beta.dens (k+1) m := by
    funext x
    unfold Beta.dens
    rw [pow_succ]
    ring
  have n := Beta.normalized (k+1) m
  have l := Beta.left_coeff k m
  unfold supply
  rw [f,← mul_assoc,← l]
  change _ * _ * Beta.mass _ _ = _
  rw [mul_comm (Beta.norm _ _) _,mul_assoc,n,mul_one]

end
end Prophet58.CurveTransfer
