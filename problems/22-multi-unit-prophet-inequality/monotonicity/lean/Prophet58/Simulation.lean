import Prophet58.Law

/-!
The shorter tree score is attainable in the sense needed for lower bounds:
its layer integral is no greater than the optimal Bellman value, multiplied
by M at the root. This proof uses one original nonnegative distribution
throughout, including the case of atoms. It requires no regularity of the
upper quantile function.
-/

namespace Prophet58
noncomputable section
open MeasureTheory

inductive Fits : ℕ → ℕ → Tree → Prop where
  | full (b : ℕ) : Fits 0 b (.full b)
  | forced (k : ℕ) (c : ℝ) : Fits (k+1) 0 (.forced (k+1:ℝ) c)
  | step {k b : ℕ} {s r : Tree} (p w z : ℝ)
      (hs : Fits k (b+1) s) (hr : Fits (k+1) b r) :
      Fits (k+1) (b+1) (.step p w z s r)

def reserve (L : Law) (M y : ℝ) (k b : ℕ) :=
  y*online L (k+b-1) k + (M-y)*online L (k+b) k

/-- The two Bellman inequalities for real decisions at one virtual interior
visit. The slack req - y is credited to the second real row. -/
theorem simulation_step (L : Law) {M y p w z : ℝ} (k b : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ M)
    (hz : 0 ≤ z) (hz' : z ≤ M-1) (hy : y ≤ req p w z) :
    Integrable (fun t => actual M (freq L t) y p w z) heights ∧
    (∫ t, actual M (freq L t) y p w z ∂heights) +
      mix p (reserve L M w k (b+1)) (reserve L M z (k+1) b)
      ≤ reserve L M y (k+1) (b+1) := by
  have h1 := mul_nonneg hp hw
  have h2 := mul_nonneg (sub_nonneg.mpr hp') hz
  have h3 := mul_nonneg hp (sub_nonneg.mpr hw')
  have h4 := add_nonneg
      (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hz'))
      (sub_nonneg.mpr hy)
  have i := int_layer L h1 h2
  have j := int_layer L h3 h4
  refine ⟨i.add j, ?_⟩
  have a := row_value L (k+b) k h1 h2
  have c := row_value L (k+b+1) k h3 h4
  unfold actual
  rw [integral_add i j]
  unfold reserve
  rw [show k+(b+1)=k+b+1 by omega, show k+1+b=k+b+1 by omega,
      show k+1+(b+1)=k+b+1+1 by omega]
  simp only [Nat.add_sub_cancel]
  unfold req mix at c ⊢
  linarith only [a,c]

theorem integral_mix (p : ℝ) {F G : ℝ → ℝ} (hf : Integrable F heights)
    (hg : Integrable G heights) :
    Integrable (fun t => mix p (F t) (G t)) heights ∧
    (∫ t, mix p (F t) (G t) ∂heights) =
      mix p (∫ t, F t ∂heights) (∫ t, G t ∂heights) := by
  have i := hf.const_mul p
  have j := hg.const_mul (1-p)
  refine ⟨i.add j, ?_⟩
  unfold mix
  rw [integral_add i j, integral_const_mul, integral_const_mul]

theorem realized (L : Law) {k b : ℕ} {M cap y : ℝ} {f : ℝ → ℝ} {t : Tree}
    (ht : Fits k b t) (hv : Valid M cap f b y t) :
    Integrable (fun a => shorter M (freq L a) y t) heights ∧
    (∫ a, shorter M (freq L a) y t ∂heights) ≤ reserve L M y k b := by
  induction ht generalizing y with
  | full b =>
    refine ⟨by simp [shorter], ?_⟩
    simp only [shorter, integral_zero,reserve]
    exact add_nonneg (mul_nonneg hv.range.1 (online_nonnegative _ _ _))
      (mul_nonneg (sub_nonneg.mpr hv.range.2) (online_nonnegative _ _ _))
  | forced k c =>
    simp only [shorter]
    refine ⟨(freq_int L).mul_const _, ?_⟩
    rw [integral_mul_const, freq_mean]
    unfold reserve
    rw [online_full L _ _ (by omega), online_full L _ _ (by omega)]
    simp only [Nat.add_zero,Nat.add_sub_cancel,Nat.cast_succ]
    exact le_of_eq (by ring)
  | @step k b s r p w z hs hr ihs ihr =>
    cases hv with
    | step hy hy' hp hc hp1 hz rule left right =>
      have hu : y ≤ req p w (f w) := by
        have hm := (skip_feasible hy hp1.le rule).2
        unfold req
        linarith only [hm]
      obtain ⟨i,a⟩ := simulation_step L k b hp.le hp1.le left.range.1 left.range.2
        right.range.1 hz hu
      obtain ⟨j,l⟩ := ihs left
      obtain ⟨v,u⟩ := ihr right
      obtain ⟨w',e⟩ := integral_mix p j v
      simp only [shorter]
      refine ⟨i.add w', ?_⟩
      rw [integral_add i w', e]
      exact (add_le_add le_rfl (mix_mono hp.le hp1.le l u)).trans a

/-- A fixed-law conclusion expressed directly with the optimal Bellman
recursion at one fewer draw. -/
theorem realized_root (L : Law) {k b : ℕ} {cap : ℝ} {f : ℝ → ℝ} {t : Tree}
    (ht : Fits k b t) (hv : Valid b cap f b b t) :
    (∫ a, shorter b (freq L a) b t ∂heights) ≤ b*online L (k+b-1) k := by
  simpa only [reserve,sub_self,zero_mul,add_zero] using (realized L ht hv).2

end
end Prophet58
