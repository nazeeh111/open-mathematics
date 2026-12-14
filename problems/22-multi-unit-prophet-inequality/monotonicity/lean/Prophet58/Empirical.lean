import Prophet58.LayerPay

/-!
Equal-weight finite probability laws. Every initial segment of the
list gives a lower bound for the integrated upper quantile. The
Bellman formula becomes a maximum over initial segments when sorted.
-/

namespace Prophet58.Threshold
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

def initial (x : ℕ → ℝ) (n r : ℕ) :=
  ∑ i ∈ Finset.range r, ENNReal.ofReal (1/(n:ℝ)) • Measure.dirac (x i)

variable (x : ℕ → ℝ) (n r : ℕ)

theorem initial_mass : initial x n r univ = ENNReal.ofReal ((r:ℝ)/n) := by
  simp only [initial,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _),mul_one,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    mul_one_div]

theorem initial_int (f : ℝ → ℝ) : Integrable f (initial x n r) :=
  integrable_finset_sum_measure.mpr (fun _ _ =>
    integrable_dirac.smul_measure ENNReal.ofReal_ne_top)

theorem initial_nn (hx : ∀ i, 0 ≤ x i) : ∀ᵐ v ∂initial x n r, 0 ≤ v := by
  rw [ae_iff,initial,Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp [Measure.dirac_apply,indicator,hx]

theorem initial_eval (f : ℝ → ℝ) :
    (∫ v, f v ∂initial x n r) = (∑ i ∈ Finset.range r, f (x i)) / n := by
  rw [initial,integral_finset_sum_measure (fun _ _ =>
    integrable_dirac.smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,
    ENNReal.toReal_ofReal (show 0 ≤ 1/(n:ℝ) by positivity),← Finset.mul_sum]
  ring

theorem initial_le {a b : ℕ} (hab : a ≤ b) (s : Set ℝ) :
    initial x n a s ≤ initial x n b s := by
  rw [initial,initial,Measure.finset_sum_apply,Measure.finset_sum_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => bot_le)

structure Sample where
  atoms : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ atoms i
  sorted : Antitone atoms
  size : ℕ
  nonempty : 0 < size
  positive : 0 < (∑ i ∈ Finset.range size, atoms i) / size

namespace Sample
variable (Z : Sample)

def law : Law where
  μ := initial Z.atoms Z.size Z.size
  prob := ⟨by
    rw [initial_mass,div_self (Nat.cast_ne_zero.mpr Z.nonempty.ne'), ENNReal.ofReal_one]⟩
  nn := initial_nn _ _ _ Z.nonneg
  finite := initial_int _ _ _ _
  positive := by rw [initial_eval]; exact Z.positive

def total (r : ℕ) := ∑ i ∈ Finset.range r, Z.atoms i

theorem mean_eq : mean Z.law = Z.total Z.size / Z.size :=
  initial_eval _ _ _ (fun x => x)

theorem initial_segment {r : ℕ} (hr : r ≤ Z.size) {q : ℝ} (hq : (r:ℝ)/Z.size ≤ q) :
    Z.total r / Z.size ≤ integrated Z.law q := by
  let μ := initial Z.atoms Z.size r
  let t := fun y => μ.real {x | y < x}
  have mono : Antitone (fun y => μ {x | y < x}) :=
    fun _ _ h => measure_mono (fun _ e => lt_of_le_of_lt h e)
  have nn : (0 : ℝ → ℝ) ≤ᵐ[μ] (fun x => x) := initial_nn _ _ _ Z.nonneg
  have h := initial_int Z.atoms Z.size r (fun x => x)
  have i : Integrable t heights := by
    apply integrable_toReal_of_lintegral_ne_top mono.measurable.aemeasurable
    unfold heights
    rw [← lintegral_eq_lintegral_meas_lt μ nn h.aemeasurable]
    exact h.lintegral_lt_top.ne
  have u : Z.total r / Z.size = ∫ y, t y ∂heights :=
    (initial_eval Z.atoms Z.size r (fun x => x)).symm.trans
      (h.integral_eq_integral_meas_lt nn)
  rw [u]
  apply integral_mono i (part_int _ _)
  intro y
  apply le_min
  · refine le_trans (measureReal_mono (μ := μ) (subset_univ _) ?_) ?_
    · rw [show μ = initial Z.atoms Z.size r by rfl,initial_mass]
      exact ENNReal.ofReal_ne_top
    rw [Measure.real,show μ = initial Z.atoms Z.size r by rfl,initial_mass,
      ENNReal.toReal_ofReal (by positivity)]
    exact hq.trans (le_max_left _ _)
  exact ENNReal.toReal_mono (measure_ne_top Z.law.μ _) (initial_le _ _ hr _)

theorem block (s t : ℝ) (n : ℕ) :
    ∃ r ≤ n, (∑ i ∈ Finset.range n, max (Z.atoms i+s) t)
      = Z.total r + r*s + ((n:ℝ)-r)*t := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [total]⟩
  | succ n ih =>
    rcases le_total t (Z.atoms n+s) with h|h
    · refine ⟨n+1,le_rfl,?_⟩
      have he : ∀ i ∈ Finset.range (n+1), max (Z.atoms i+s) t = Z.atoms i+s := by
        intro i hi
        exact max_eq_left (h.trans (add_le_add_right
          (Z.sorted (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) s))
      rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_range,nsmul_eq_mul,sub_self,zero_mul,add_zero,total]
    · obtain ⟨r,hr,u⟩ := ih
      refine ⟨r,by omega,?_⟩
      rw [Finset.sum_range_succ,max_eq_right h,u,Nat.cast_succ]
      ring

theorem bellman (i j : ℕ) :
    ∃ r ≤ Z.size, online Z.law (i+1) (j+1) = Z.total r/Z.size +
      mix ((r:ℝ)/Z.size) (online Z.law i j) (online Z.law i (j+1)) := by
  obtain ⟨r,hr,e⟩ := Z.block (online Z.law i j) (online Z.law i (j+1)) Z.size
  refine ⟨r,hr,?_⟩
  rw [online]
  change (∫ v, max (v+online Z.law i j) (online Z.law i (j+1))
    ∂initial Z.atoms Z.size Z.size) = _
  rw [initial_eval,e,mix]
  have hn : (Z.size:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Z.nonempty.ne'
  field_simp
  ring

end Sample
end
end Prophet58.Threshold
