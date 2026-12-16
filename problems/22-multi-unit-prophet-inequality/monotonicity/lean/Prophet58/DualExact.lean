import Prophet58.DualIntegrate
import Prophet58.Calibrated
import Prophet58.Seed
import Prophet58.Selections

/-! Both sides of the dual comparison for arbitrary shorter laws.
The selection and rejection continuations are combined at one incoming
state. This argument does not invoke the primal transfer inequality. -/
namespace Prophet58.Dual
noncomputable section
open MeasureTheory

variable (L : Law) {k m : ℕ}

theorem tree_integral {t : Tree} {cap y : ℝ} {b : ℕ}
    (v : Valid (m+2) cap (feedback m) b y t) :
    Integrable (fun x => sumFee (due m (freq L x)) t) heights ∧
    (∫ x, sumFee (due m (freq L x)) t ∂heights) =
      mean L * sumFee (amount m (oddsValue L)) t := by
  induction v with
  | full | forced => simp [sumFee]
  | @step b y p w s r hy hy' hp hc hb hf rule vl vr il ir =>
    obtain ⟨i,e⟩ := due_integral L m hp hb.le
    obtain ⟨j,f⟩ := integral_mix p il.1 ir.1
    simp only [sumFee]
    refine ⟨i.add j,?_⟩
    rw [integral_add i j,f,e,il.2,ir.2]
    unfold mix
    ring

/-- The common quantity between the two comparisons. -/
def intermediate (k m : ℕ) (t : Tree) :=
  mean L * (sumFee (amount m (oddsValue L)) t + ((m:ℝ)+2)*(k+1:ℝ))

theorem lower (C : Calibration k m) :
    (m+2:ℝ)*val (k+1) (k+m+3)*prophet L (k+m+2) (k+1) +
      mean L * deficit C.t ≤ intermediate L k m C.t := by
  let a := ((m:ℝ)+2)*val (k+1) (k+m+3)
  let b := deficit C.t - ((m:ℝ)+2)*(k+1:ℝ)
  have i := (prophet_integrable L (k+m+2) (k+1)).const_mul a
  have j := (freq_int L).mul_const b
  obtain ⟨h,e⟩ := tree_integral L C.valid
  have w := integral_mono (i.add j) h
    (fun x => due_lower C.allocated C.fit C.pool (freq_range L x).1 (freq_range L x).2)
  simp only [Pi.add_apply] at w
  rw [integral_add i j,integral_const_mul,integral_mul_const,freq_mean,e] at w
  unfold intermediate prophet
  dsimp only [a,b] at w
  linarith only [w]

theorem upper (C : Calibration k m) :
    intermediate L k m C.t ≤ (m+2:ℝ)*online L (k+m+2) (k+1) +
      mean L * cost (m+2) C.t := by
  have u := root (table_supports L) C.allocated C.fit C.valid
  have l := mul_le_mul_of_nonneg_left u (show 0 ≤ mean L from L.positive.le)
  rw [mul_add,mul_left_comm (mean L) ((m:ℝ)+2),scale_table,
    show k+1+(m+1)=k+m+2 by omega,Nat.cast_succ] at l
  unfold intermediate
  linarith only [l]

theorem comparison (C : Calibration k m) :
    (m+2:ℝ)*val (k+1) (k+m+3)*prophet L (k+m+2) (k+1) +
      mean L * (deficit C.t - cost (m+2) C.t) ≤
        (m+2:ℝ)*online L (k+m+2) (k+1) := by
  linarith only [(lower L C).trans (upper L C)]

theorem all_laws (k m : ℕ) :
    ∃ C : Calibration k m, ∀ L : Law,
      Supports (oddsValue L) (table L) ∧
      (m+2:ℝ)*val (k+1) (k+m+3)*prophet L (k+m+2) (k+1) +
        mean L * deficit C.t ≤ intermediate L k m C.t ∧
      intermediate L k m C.t ≤ (m+2:ℝ)*online L (k+m+2) (k+1) +
        mean L * cost (m+2) C.t := by
  obtain ⟨C⟩ := calibration k m
  exact ⟨C,fun F => ⟨table_supports F,lower F C,upper F C⟩⟩

end
end Prophet58.Dual
