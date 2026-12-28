import Prophet58.Calibrated
import Prophet58.LayerPay
import Prophet58.Seed

/-! A constructive strict improvement whenever a calibrated transfer pays
a positive multiple of the shorter mean. The subsidiary rule below only
needs the first observation crossing its threshold. No finite table
of deletion costs is used. -/

namespace Prophet58.Backup
noncomputable section
open MeasureTheory Threshold
set_option maxHeartbeats 1400000

theorem missed {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)
    {n k : ℕ} (hk : k < n) :
    Beta.capped q n k + q^(k+1) ≤ n*q := by
  induction k generalizing n with
  | zero =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Beta.capped,zero_add,pow_one,Nat.cast_succ,add_mul,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  | succ k ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have a := mul_le_mul_of_nonneg_left (ih (show k < i by omega)) hq
    have b := mul_le_mul_of_nonneg_left (cap_range hq hu i (k+1)).2 (sub_nonneg.mpr hu)
    rw [Beta.capped,Nat.cast_succ,pow_succ q (k+1)]
    linarith only [a,b]

theorem backup (L : Law) (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ut : t ≤ 1) :
    n*(1-(n:ℝ)*t)*integrated L t ≤ online L n (k+1) := by
  induction n with
  | zero => simp [online]
  | succ n ih =>
    have a := row_value L n k ht (sub_nonneg.mpr ut)
    rw [show t+(1-t)=1 by ring,one_mul] at a
    simp only [layer,show t+(1-t)=1 by ring,mul_one] at a
    have b : integrated L t + t*online L n k + (1-t)*online L n (k+1)
        ≤ online L (n+1) (k+1) := by
      simpa only [integrated,portion,max_eq_left ht] using a
    rw [Nat.cast_succ]
    have p := (part_range L t).1
    have d : 0 ≤ ((n:ℝ)+1)*t*integrated L t + (n:ℝ)^2*t^2*integrated L t := by
      positivity
    linarith only [b,d,mul_nonneg ht (online_nonnegative L n k),
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ut)]

theorem layer_gain {n k : ℕ} {q t c e : ℝ} (h : k < n)
    (hq : 0 ≤ q) (hu : q ≤ 1) (ht : 0 ≤ t) (hc : 0 ≤ c) (he : 0 ≤ e)
    (eq : e*n = c*t^k) :
    (c+e)*Beta.capped q n k ≤ n*c*q+e*n*min t q := by
  have bound : t^k*(q-min t q) ≤ q^(k+1) := by
    rcases le_total q t with hq'|hq'
    · rw [min_eq_right hq',sub_self,mul_zero]
      positivity
    rw [min_eq_left hq',pow_succ]
    exact (mul_le_mul_of_nonneg_left (sub_le_self q ht) (by positivity : 0 ≤ t^k)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hq' k) hq)
  have a := mul_le_mul_of_nonneg_left (missed hq hu h) hc
  have b := mul_le_mul_of_nonneg_left (cap_range hq hu n k).2 he
  linarith only [a,b,mul_le_mul_of_nonneg_left bound hc,
    congrArg (fun s : ℝ => s*(q-min t q)) eq]

theorem integrated_gain (L : Law) {n k : ℕ} {t c e : ℝ} (h : k < n)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (he : 0 ≤ e) (eq : e*n = c*t^k) :
    (c+e)*prophet L n k ≤ n*c*mean L + e*n*integrated L t := by
  have a := (freq_int L).const_mul ((n:ℝ)*c)
  have b := (part_int L t).const_mul (e*n)
  rw [prophet,← freq_mean,integrated,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_add a b]
  apply integral_mono ((prophet_integrable L n k).const_mul (c+e)) (a.add b)
  intro x
  simp only [Pi.add_apply,portion,max_eq_left ht]
  exact layer_gain h (freq_range L x).1 (freq_range L x).2 ht hc he eq

def cutoff (n : ℕ) (g : ℝ) := (1-g)/(2*n)

def extra (n k : ℕ) (g c : ℝ) := c * cutoff n g ^ k / n

def improved (n k : ℕ) (g c : ℝ) :=
  (g + extra n k g c) / (1 + extra n k g c / (1-(n:ℝ)*cutoff n g))

theorem strengthen {n k : ℕ} (h : k+1 < n) {g c : ℝ}
    (hg : 0 ≤ g) (lg : g < 1) (hc : 0 < c)
    (pay : ∀ L : Law, (g-c)*prophet L n (k+1) + n*c*mean L ≤ online L n (k+1)) :
    g < improved n (k+1) g c ∧ improved n (k+1) g c ≤ val (k+1) n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let t := cutoff n g
  let e := extra n (k+1) g c
  let v := 1 - (n:ℝ)*t
  have ht : 0 < t := div_pos (sub_pos.mpr lg) (by positivity)
  have ut : t ≤ 1 := by
    unfold t cutoff
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1,hg]
  have et : t*(2*n) = 1-g := div_mul_cancel₀ _ (by positivity)
  have gt : g < v := by unfold v; linarith only [et,lg]
  have hv := hg.trans_lt gt
  have he : 0 < e := by unfold e extra; change 0 < c * t^(k+1) / n; positivity
  have eq : e*n = c*t^(k+1) := div_mul_cancel₀ _ hn.ne'
  have den : 0 < 1+e/v := by positivity
  change g < (g+e)/(1+e/v) ∧ (g+e)/(1+e/v) ≤ val (k+1) n
  constructor
  · rw [lt_div_iff₀ den]
    have p : g*(e/v) < e := by
      rw [← mul_div_assoc,div_lt_iff₀ hv,mul_comm g]
      exact mul_lt_mul_of_pos_left gt he
    linarith only [p]
  apply val_lower
  intro L
  have hp : 0 < prophet L n (k+1) := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hi]
    exact L.positive.trans_le (prophet_min L i k)
  rw [div_le_div_iff₀ den hp]
  have a := integrated_gain L h ht.le hc.le he.le eq
  have b : e*n*integrated L t ≤ online L n (k+1)*(e/v) := by
    rw [← mul_div_assoc,le_div_iff₀ hv]
    have p : n*v*integrated L t ≤ online L n (k+1) := backup L n k ht.le ut
    linarith only [mul_le_mul_of_nonneg_right p he.le]
  linarith only [pay L,a,b]

theorem cost_nonnegative {M p y : ℝ} {f : ℝ → ℝ} {b : ℕ} {t : Tree}
    (h : Valid M p f b y t) : 0 ≤ cost y t := by
  induction h with
  | full => exact le_rfl
  | forced h => exact h
  | step _ _ hp _ hp1 _ _ _ _ hs hr =>
    exact add_nonneg (mul_nonneg hp.le hs) (mul_nonneg (sub_nonneg.mpr hp1.le) hr)

def credit {i j : ℕ} (C : Calibration i j) :=
  (deficit C.t-cost (j+2) C.t)/((j+2:ℝ)*(i+j+2:ℝ))

/-- The bound uses the actual cost on a single calibrated tree. -/
theorem stronger_tree {i j : ℕ} (C : Calibration i j) (h : 0 < credit C) :
    let r := IID.ratioInf (i+1) (i+j+3)
    let g := r+credit C
    g < improved (i+j+2) (i+1) g (credit C) ∧
      improved (i+j+2) (i+1) g (credit C) ≤ IID.ratioInf (i+1) (i+j+2) := by
  rw [IID.original (show i+1 ≤ i+j+3 by omega),IID.original (show i+1 ≤ i+j+2 by omega)]
  dsimp only
  let r := val (i+1) (i+j+3)
  have hr : 0 ≤ r := by
    apply val_lower
    intro L
    exact div_nonneg (online_nonnegative L _ _)
      (L.positive.le.trans (prophet_min L (i+j+2) i))
  have eq : credit C*((j+2:ℝ)*(i+j+2:ℝ)) = deficit C.t-cost (j+2) C.t :=
    div_mul_cancel₀ _ (by positivity)
  have big : (i+1:ℝ) < (j+2:ℝ)*(i+j+2:ℝ) := by
    nlinarith [show 0 ≤ (i:ℝ) by positivity, show 0 ≤ (j:ℝ) by positivity]
  have lg : r+credit C < 1 := by
    have ne : credit C*(i+1:ℝ) < (i+1:ℝ)*(1-r) := by
      have a := mul_lt_mul_of_pos_left big h
      have b : deficit C.t = (i+1:ℝ)*(1-r) := C.exact_deficit
      linarith only [a,eq,b,cost_nonnegative C.valid]
    have u : credit C < 1-r := lt_of_mul_lt_mul_right (by rwa [mul_comm (1-r)]) (by positivity : (0:ℝ) ≤ i+1)
    linarith only [u]
  refine strengthen (by omega : i+1 < i+j+2) (add_nonneg hr h.le) lg h ?_
  intro L
  rw [add_sub_cancel_right]
  push_cast
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < j+2)
  linarith only [C.reward L,congrArg (fun x : ℝ => x*mean L) eq]

theorem all_budgets (i j : ℕ) :
    ∃ C : Calibration i j, 0 < credit C →
      IID.ratioInf (i+1) (i+j+3) + credit C < IID.ratioInf (i+1) (i+j+2) := by
  obtain ⟨C⟩ := calibration i j
  refine ⟨C,fun h => ?_⟩
  have a := stronger_tree C h
  exact a.1.trans_le a.2

theorem seeded {i j : ℕ} (C : Calibration i j) (h : 0 < credit C)
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    IID.seededValue ν' (i+1) (i+j+3) + credit C < IID.seededValue ν (i+1) (i+j+2) := by
  rw [IID.seeded_original,IID.seeded_original]
  have a := stronger_tree C h
  exact a.1.trans_le a.2

end
end Prophet58.Backup

#print axioms Prophet58.Backup.missed
#print axioms Prophet58.Backup.backup
#print axioms Prophet58.Backup.layer_gain
#print axioms Prophet58.Backup.integrated_gain
#print axioms Prophet58.Backup.strengthen
#print axioms Prophet58.Backup.cost_nonnegative
#print axioms Prophet58.Backup.stronger_tree
#print axioms Prophet58.Backup.all_budgets
#print axioms Prophet58.Backup.seeded
