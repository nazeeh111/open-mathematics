import Prophet58.RankKernel
import Prophet58.Seed

/-! Simultaneous guarantees for the longer word and for the result of
removing one rejection. The ratio is the IID infimum over laws. -/
namespace Prophet58.Rank
noncomputable section
open Real

variable {k m : ℕ} {q : ℝ}

def original (q : ℝ) : Tree → ℝ
  | .full _ => 0
  | .forced j _ => q*j
  | .step p _ _ s t => min p q + mix p (original q s) (original q t)

theorem long_label (P : Label) (q : ℝ) : P.avg (fun x => min x q) ≤ min P.rate q := by
  have e (x : ℝ) : layer q (x*1) ((1-x)*1) = min x q := by
    rw [layer,mul_one,mul_one,show x+(1-x)=1 by ring,mul_one]
  rw [← e]
  exact avg_layer P (by fun_prop) 1 1 q (fun x => (e x).ge)

theorem labelled {t : Tree} {J : Functional} (a : Allocated m t J) (q : ℝ) :
    J (fun x => min x q) ≤ original q t := by
  induction a with
  | full => exact le_rfl
  | forced j P hj =>
    rw [original,mul_comm q]
    exact mul_le_mul_of_nonneg_left ((long_label P q).trans (min_le_right _ _)) hj
  | step P _ _ _ _ _ u v =>
    exact add_le_add (long_label P q) (mix_mono (rate_range P).1 (rate_range P).2 u v)

theorem long (C : Calibration k m) (hq : 0 ≤ q) (hu : q ≤ 1) :
    IID.ratioInf (k+1) (k+m+3) * Beta.capped q (k+m+3) (k+1) ≤ original q C.t := by
  have e := labelled C.allocated q
  rw [C.pool _ (by fun_prop),← Threshold.supplied,Threshold.capped_mass k (m+1) ⟨hq,hu⟩,
      show k+(m+1)+2=k+m+3 by omega] at e
  rw [IID.original (by omega)]
  exact e

theorem legal (C : Calibration k m) :
    Legal (m+2) C.p (m+2) (m+2:ℕ) C.t := by
  simpa only [Legal,Nat.cast_add,Nat.cast_ofNat,Nat.add_sub_cancel] using C.valid

theorem short (C : Calibration k m) (hq : 0 ≤ q) (hu : q ≤ 1) (A : Test) :
    IID.ratioInf (k+1) (k+m+3) * Beta.capped q (k+m+2) (k+1) +
      q*(deficit C.t - cost (m+2) C.t)/(m+2:ℝ) ≤
        payoff (m+2) (k+1) C.t q A := by
  refine le_trans ?_ (price_bound (by omega) (legal C) C.fit q A)
  have e := (add_le_add (beta_target C.allocated C.pool hq hu) le_rfl).trans
    (coverage C.valid hq)
  rw [IID.original (by omega),Nat.cast_add,Nat.cast_ofNat,le_div_iff₀ (by positivity),
    add_mul,div_mul_cancel₀ _ (by positivity),mul_comm _ ((m:ℝ)+2)]
  exact e

theorem distance_bounds (C : Calibration k m) :
    cost (m+2) C.t / (m+2:ℝ) ≤ variation (m+2) C.t ∧
      variation (m+2) C.t ≤ 2*√((min (k+1) (m+2) : ℕ):ℝ)/(m+2:ℝ) := by
  rw [variation_eq]
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    And.intro (floor_bound (by omega) (legal C))
      (uniform (by omega) (by omega) (legal C) C.fit)

end
end Prophet58.Rank
