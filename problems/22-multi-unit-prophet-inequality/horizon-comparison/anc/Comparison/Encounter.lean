import Prophet58.Calibrated
import Prophet58.Seed

/-! A local comparison using the actual marginal values of the shorter law.
The split chosen at a state need not produce the weight used at the
next state. The discrepancy is paid exactly as a linear combination of
two successive differences of marginal values. -/

namespace Prophet58.Encounter
open Set MeasureTheory
noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def gain (L : Law) (j b : ℕ) :=
  online L (j+b) j - online L (j+b-1) j

def edge (L : Law) (j b : ℕ) (p w z : ℝ) :=
  p * ((b:ℝ)+1-w) * (gain L (j+1) (b+1) - gain L j (b+1)) -
  (1-p) * ((b:ℝ)-z) * (gain L (j+1) b - gain L (j+1) (b+1))

def total (L : Law) : Tree → ℕ → ℕ → ℝ
  | .full _, _, _ => 0
  | .forced _ _, _, _ => 0
  | .step p w z s r, j, b =>
     edge L (j-1) (b-1) p w z +
       mix p (total L s (j-1) b) (total L r j (b-1))

theorem shift (L : Law) (M y : ℝ) (j b : ℕ) :
    reserve L M y j b = reserve L M b j b + ((b:ℝ)-y)*gain L j b := by
  unfold reserve gain
  ring

theorem account (L : Law) (M p w z : ℝ) (j b : ℕ) :
    reserve L M (req p w z) (j+1) (b+1) -
        mix p (reserve L M w j (b+1)) (reserve L M z (j+1) b) =
    reserve L M (b+1:ℕ) (j+1) (b+1) -
        mix p (reserve L M (b+1:ℕ) j (b+1)) (reserve L M b (j+1) b) +
        edge L j b p w z := by
  rw [shift L M (req p w z),shift L M w,shift L M z]
  unfold edge req mix
  push_cast
  ring

theorem aim (L : Law) (M p w z : ℝ) (j b : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ M) (hz : 0 ≤ z ∧ z ≤ M-1) :
    Integrable (fun a => split M (freq L a) p w z) heights ∧
    (∫ a, split M (freq L a) p w z ∂heights) +
      mix p (reserve L M (b+1:ℕ) j (b+1)) (reserve L M b (j+1) b) ≤
      reserve L M (b+1:ℕ) (j+1) (b+1) + edge L j b p w z := by
  obtain ⟨i,h⟩ := simulation_step L j b hp hp' hw.1 hw.2 hz.1 hz.2
    (le_refl (req p w z))
  simp only [actual,sub_self,add_zero] at i h
  unfold split
  exact ⟨i,by linarith only [h,account L M p w z j b]⟩

variable {j b k m : ℕ} {t : Tree} {F : Functional} {r : ℝ}

theorem telescope (L : Law) (a : Allocated m t F) (v : Fits j b t) :
    Integrable (fun x => target (m+2) (freq L x) t) heights ∧
    (∫ x, target (m+2) (freq L x) t ∂heights) + mean L * deficit t ≤
      reserve L (m+2) b j b + total L t j b := by
  induction a generalizing j b with
  | full l =>
    cases v
    refine ⟨by simp [target], ?_⟩
    simp only [target,integral_zero,deficit,total,mul_zero,zero_add,add_zero,reserve]
    have e (n : ℕ) : online L n 0 = 0 := by cases n <;> rfl
    simp [e]
  | forced j P hj =>
    cases v
    refine ⟨(freq_int L).mul_const _, ?_⟩
    simp only [target,integral_mul_const,freq_mean,deficit,total,reserve]
    rw [online_full L _ _ (by omega), online_full L _ _ (by omega)]
    simp only [Nat.add_zero,Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_succ]
    exact le_of_eq (by ring)
  | step P d l u _ _ ihs ihr =>
    cases v with
    | @step j b s r p w z left right =>
      obtain ⟨i,si⟩ := ihs left
      obtain ⟨e,ri⟩ := ihr right
      obtain ⟨a,c⟩ := integral_mix P.rate i e
      obtain ⟨i',q⟩ := rate_range P
      obtain ⟨g,o⟩ := aim L (m+2) P.rate (takeMass m d) (passMass m d) j b
        i' q (take_range m ⟨l,u⟩) (pass_range m ⟨l,u⟩)
      have x := mix_mono i' q si ri
      simp only [target,total,deficit,Nat.add_sub_cancel]
      refine ⟨g.add a, ?_⟩
      unfold takeMass passMass at g o
      rw [integral_add g a,c]
      unfold mix at x o ⊢
      linarith only [o,x]

theorem comparison (L : Law) (a : Allocated m t F)
    (f : Fits (k+1) (m+2) t) (pool : Pooled k m r F) :
    ((m:ℝ)+2)*r*prophet L (k+m+2) (k+1) + mean L * deficit t ≤
      ((m:ℝ)+2)*online L (k+m+2) (k+1) + total L t (k+1) (m+2) := by
  obtain ⟨i,u⟩ := telescope L a f
  have low (x : ℝ) :
      ((m:ℝ)+2)*r*Beta.capped (freq L x) (k+m+2) (k+1) ≤
      target ((m:ℝ)+2) (freq L x) t := by
    rw [mul_assoc]
    exact beta_target a pool (freq_range L x).1 (freq_range L x).2
  have e := integral_mono ((prophet_integrable L (k+m+2) (k+1)).const_mul
    (((m:ℝ)+2)*r)) i low
  rw [integral_const_mul] at e
  unfold reserve at u
  rw [show k+1+(m+2)-1=k+m+2 by omega] at u
  push_cast at u
  rw [sub_self,zero_mul,add_zero] at u
  exact (add_le_add e le_rfl).trans u

end
end Prophet58.Encounter
