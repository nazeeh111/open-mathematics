import Prophet58.TiltMark
import Prophet58.TiltLoss
import Prophet58.Transfer
import Prophet58.Sharp

/-! A comparison at the two separate infima, with the debit charged
against the coefficient of the mean of the shorter law. -/

namespace Prophet58.Tilt.Profile
noncomputable section
open Set MeasureTheory

variable {m k : ℕ} (G : Profile m) {A : Functional} {cap r : ℝ} {t : Tree}

def gain (k : ℕ) (r : ℝ) (t : Tree) :=
  ((k:ℝ)+1)*(1-r) - cost (m+2:ℝ) t - r*G.debit k

theorem layer_reward (h : G.Marked cap (k+1) (m+2) (m+2:ℝ) A t)
    (hp : Pooled k m r A) (hr : 0 ≤ r) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    (m+2:ℝ)*r*Beta.capped q (k+m+2) (k+1) + q * G.gain k r t
      ≤ shorter (m+2:ℝ) q (m+2:ℝ) t := by
  have lo := h.lower q
  rw [hp _ (G.floor_cont q)] at lo
  have pay := mul_le_mul_of_nonneg_left (G.payment k hq) hr
  unfold gap at pay
  apply le_trans _ (coverage h.valid hq.1)
  rw [(G.masses h hp).1]
  unfold gain
  linarith only [lo,pay]

theorem reward (h : G.Marked cap (k+1) (m+2) (m+2:ℝ) A t)
    (hp : Pooled k m r A) (hr : 0 ≤ r) (L : Law) :
    (m+2:ℝ)*r*prophet L (k+m+2) (k+1) + mean L * G.gain k r t
      ≤ (m+2:ℝ)*online L (k+m+2) (k+1) := by
  obtain ⟨hint,hrw⟩ := realized L h.fit h.valid
  have i := (prophet_integrable L (k+m+2) (k+1)).const_mul ((m+2:ℝ)*r)
  have j := (freq_int L).mul_const (G.gain k r t)
  have e := (integral_mono (i.add j) hint
    (fun x => G.layer_reward h hp hr (freq_range L x))).trans hrw
  simp only [Pi.add_apply] at e
  rw [integral_add i j,integral_const_mul,integral_mul_const,freq_mean] at e
  unfold reserve at e
  rw [show k+1+(m+2)-1=k+m+2 by omega,sub_self,zero_mul,add_zero] at e
  exact e

theorem compare (h : G.Marked cap (k+1) (m+2) (m+2:ℝ) A t)
    (hp : Pooled k m r A) (hr : 0 ≤ r) :
    let z := G.gain k r t
    r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ val (k+1) (k+m+2) := by
  dsimp only
  apply val_lower
  intro L
  have hd := divide_gain (k := k) (n := k+m+1) L
    (show 0 < (m+2:ℝ) by positivity) (G.reward h hp hr L)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,show (k:ℝ)+m+1+1=k+m+2 by ring] at hd
  exact hd

/-- A single schedule serves every profile and every shorter law. -/
theorem uniform (k m : ℕ) :
    let r := val (k+1) (k+m+3)
    ∃ p ∈ Ioo (0:ℝ) 1, ∃ J,
      Schedule p (k+1) (m+2) J ∧ Pooled k m r J ∧
      ∃ Q : Profile.Plan p (k+1) (m+2) J, ∀ G : Profile m, ∃ t,
        Q.matches t ∧ G.Marked p (k+1) (m+2) (m+2:ℝ) J t ∧
        (∀ L : Law, (m+2:ℝ)*r*prophet L (k+m+2) (k+1) + mean L * G.gain k r t
          ≤ (m+2:ℝ)*online L (k+m+2) (k+1)) ∧
        (let z := G.gain k r t
         r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ val (k+1) (k+m+2)) := by
  dsimp only
  have hr : 0 ≤ val (k+1) (k+m+3) := by
    apply val_lower
    intro L
    exact div_nonneg (online_nonnegative L _ _) ((show 0 ≤ mean L from L.positive.le).trans
      (prophet_min L (k+m+2) k))
  obtain ⟨p,hp,J,s,h⟩ := Threshold.pooled_schedule k m
  have encode {a b : ℕ} {F : Functional} (h : Schedule p a b F) :
      Nonempty (Plan p a b F) := by
    induction h with
    | exhausted b => exact ⟨.exhausted b⟩
    | forced j P hi => exact ⟨.forced j P hi⟩
    | visit P h0 h1 hi _ _ left right =>
      obtain ⟨ls⟩ := left
      obtain ⟨lr⟩ := right
      exact ⟨.visit P h0 h1 hi ls lr⟩
  obtain ⟨Q⟩ := encode s
  refine ⟨p,hp,J,s,h,Q,?_⟩
  intro H
  obtain ⟨t,c,ht⟩ := H.mark Q hp.2 (show 0 ≤ (m+2:ℝ) by positivity) le_rfl
  exact ⟨t,c,ht,H.reward ht h hr,H.compare ht h hr⟩

end
end Prophet58.Tilt.Profile
