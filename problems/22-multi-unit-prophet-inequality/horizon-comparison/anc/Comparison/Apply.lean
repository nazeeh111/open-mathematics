import Comparison.Evidence
import Prophet58.BoundaryComplete
import Prophet58.SkewApply

/-!
Apply the supporting-line bounds to the infima in the original IID model.

The longer horizon has K = k+1 selections, M = m+2 passes and N = k+m+3
draws. The shorter horizon has N-1 draws. We only ask for a bound on the
region left by the boundary, large selection budget and large scale proofs.
All statements about coverage of this region are explicit hypotheses.
-/
namespace Prophet58.Support
noncomputable section
open Real Channel
set_option maxHeartbeats 1200000

def Residual (k m : ℕ) : Prop :=
  5 ≤ k+1 ∧ 18 ≤ m+2 ∧ k+1 < 44*(m+2) ∧ (k+1)*(m+2) < 1849*(k+m+3)

/-- The bound supplies positivity of h and nonnegativity of μ. Each pair
of budgets may use a different degree, scale, price and family of functions. -/
def Prices (d : ℝ) (bill : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ k m, Residual k m →
    ∃ (j : ℕ) (h μ : ℝ) (W : ℕ → ℝ → ℝ), j ≤ m+1 ∧ Bound k m j h μ W ∧
      W (m+2) 0 + factor (k+1) (m+2) μ j * bill k m j ≤
        h * (Moment.estimate (k+1) (m+2) - Prophet58.scale k m / d)

/-- Charge the full beta moment. -/
def Tests (d : ℝ) : Prop := Prices d moment

/-- Retain the exact longer-horizon infimum in the charge. -/
def Actual (d : ℝ) : Prop :=
  Prices d (fun k m j => val (k+1) (k+m+3) * moment k m j)

/-- An explicit upper bound on the longer-horizon infimum suffices. -/
def Weighted (d : ℝ) : Prop :=
  Prices d (fun k m j =>
    (1 - Moment.estimate (k+1) (m+2) / (k+1)) * moment k m j)

/-- A common target for independent estimates of the deletion cost. -/
def Margins (d : ℝ) : Prop :=
  ∀ k m, Residual k m → ∃ C : Calibration k m,
    Prophet58.scale k m / d < deficit C.t - cost (m+2) C.t

variable {k m j K T : ℕ} {d h μ u s : ℝ} {W : ℕ → ℝ → ℝ}

theorem Prices.margins {bill : ℕ → ℕ → ℕ → ℝ} (p : Prices d bill)
    (cap : ∀ k m, Residual k m → Calibration k m → ∀ j, j ≤ m+1 →
      val (k+1) (k+m+3) * moment k m j ≤ bill k m j) : Margins d := by
  intro k m r
  obtain ⟨j,h,μ,W,deg,b,t⟩ := p k m r
  obtain ⟨C⟩ := calibration k m
  have charge := cap k m r C j deg
  obtain ⟨hk,hm,_⟩ := r
  exact ⟨C,b.margin C (by omega) (by omega) deg charge t⟩

theorem Actual.margins (p : Actual d) : Margins d :=
  Prices.margins p (fun _ _ _ _ _ _ => le_rfl)

theorem Weighted.margins (p : Weighted d) : Margins d := by
  apply Prices.margins p
  intro k m r C j _
  obtain ⟨hk,hm,_⟩ := r
  exact mul_le_mul_of_nonneg_right (val_cap C (by omega) (by omega))
    (moment_positive k m j).le

theorem Tests.margins (p : Tests d) : Margins d := by
  apply Prices.margins p
  intro k m _ C j _
  have a := Bulk.positive_deficit C.valid
  rw [C.exact_deficit] at a
  have v := sub_nonneg.mp (nonneg_of_mul_nonneg_right a
    (by positivity : (0:ℝ) < k+1))
  exact mul_le_of_le_one_left (moment_positive k m j).le v

/-- Each cutoff equality is covered by the corresponding outer theorem. -/
theorem split (hk : 1 ≤ K) (ht : K ≤ T) :
    1/(400*(T:ℝ))*√(K/(((T:ℝ)+1)*((T:ℝ)+1-K))) <
      IID.ratioInf K T - IID.ratioInf K (T+1) ∨
    ∃ k m, K = k+1 ∧ T = k+m+2 ∧ Residual k m := by
  by_cases b : T+1-K ≤ 17
  · exact Or.inl (IID.through_seventeen hk ht b)
  by_cases q : K ≤ 4 ∨ 44*(T+1-K) ≤ K
  · exact Or.inl (IID.outer_gap hk ht (q.imp_right fun a => Or.inr (Or.inl a)))
  by_cases a : 1849*(T+1) ≤ K*(T+1-K)
  · left
    apply Skew.strong hk ht
    have t := (Nat.cast_le (α:=ℝ)).mpr a
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : K ≤ T+1)] at t
    push_cast at t
    exact t
  obtain ⟨k,rfl⟩ : ∃ k, K=k+1 := ⟨K-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, T=k+m+2 := ⟨T-k-2,by omega⟩
  rw [show k+m+2+1-(k+1)=m+2 by omega] at a q
  exact Or.inr ⟨k,m,rfl,rfl,by omega,by omega,by omega,lt_of_not_ge a⟩

theorem Margins.bound (p : Margins d) (hd : 400 ≤ d) (hk : 1 ≤ K) (ht : K ≤ T) :
    1/(d*(T:ℝ))*√(K/(((T:ℝ)+1)*((T:ℝ)+1-K))) <
      IID.ratioInf K T - IID.ratioInf K (T+1) := by
  rcases split hk ht with g|⟨k,m,rfl,rfl,r⟩
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) g
    have t : 0 < (T:ℝ) := Nat.cast_pos.mpr (hk.trans ht)
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hd t.le)
  obtain ⟨C,v⟩ := p _ _ r
  have a := from_margin C (show 0 ≤ d by linarith only [hd]) v
  unfold requested at a
  convert a using 1
  ring

theorem Margins.gap (p : Margins 400) (hk : 1 ≤ K) (ht : K ≤ T) :
    1/(400*(T:ℝ))*√(K/(((T:ℝ)+1)*((T:ℝ)+1-K))) <
      IID.ratioInf K T - IID.ratioInf K (T+1) :=
  p.bound le_rfl hk ht

theorem Margins.strict (p : Margins d) (hd : 0 ≤ d) (hk : 1 ≤ K) (ht : K ≤ T) :
    IID.ratioInf K (T+1) < IID.ratioInf K T := by
  apply sub_pos.mp
  rcases split hk ht with g|⟨k,m,rfl,rfl,r⟩
  · exact lt_of_le_of_lt (by positivity) g
  obtain ⟨C,v⟩ := p _ _ r
  exact lt_of_le_of_lt (mul_nonneg (by positivity) (requested_pos hk ht).le)
    (from_margin C hd v)

theorem Margins.weak (p : Margins d) (hd : 0 ≤ d) (hk : 1 ≤ K) (ht : K ≤ T) :
    IID.ratioInf K (T+1) ≤ IID.ratioInf K T :=
  (p.strict hd hk ht).le

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The two horizons can use different spaces of private random seeds. -/
theorem Margins.independent_bound (p : Margins d)
    (ν : MeasureTheory.Measure Ω) (ν' : MeasureTheory.Measure Ω')
    [MeasureTheory.IsProbabilityMeasure ν] [MeasureTheory.IsProbabilityMeasure ν']
    (hd : 400 ≤ d) (hk : 1 ≤ K) (ht : K ≤ T) :
    1/(d*(T:ℝ))*√(K/(((T:ℝ)+1)*((T:ℝ)+1-K))) <
      IID.seededValue ν K T - IID.seededValue ν' K (T+1) := by
  rw [IID.seeded_original,IID.seeded_original]
  exact p.bound hd hk ht

theorem Margins.seeded_bound (p : Margins d) (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hd : 400 ≤ d) (hk : 1 ≤ K) (ht : K ≤ T) :
    1/(d*(T:ℝ))*√(K/(((T:ℝ)+1)*((T:ℝ)+1-K))) <
      IID.seededValue ν K T - IID.seededValue ν K (T+1) :=
  p.independent_bound ν ν hd hk ht

theorem Margins.seeded_gap (p : Margins 400) (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hk : 1 ≤ K) (ht : K ≤ T) :
    1/(400*(T:ℝ))*√(K/(((T:ℝ)+1)*((T:ℝ)+1-K))) <
      IID.seededValue ν K T - IID.seededValue ν K (T+1) :=
  p.seeded_bound ν le_rfl hk ht

theorem Margins.independent_strict (p : Margins d)
    (ν : MeasureTheory.Measure Ω) (ν' : MeasureTheory.Measure Ω')
    [MeasureTheory.IsProbabilityMeasure ν] [MeasureTheory.IsProbabilityMeasure ν']
    (hd : 0 ≤ d) (hk : 1 ≤ K) (ht : K ≤ T) :
    IID.seededValue ν' K (T+1) < IID.seededValue ν K T := by
  rw [IID.seeded_original,IID.seeded_original]
  exact p.strict hd hk ht

theorem Margins.seeded_strict (p : Margins d) (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hd : 0 ≤ d) (hk : 1 ≤ K) (ht : K ≤ T) :
    IID.seededValue ν K (T+1) < IID.seededValue ν K T :=
  p.independent_strict ν ν hd hk ht

theorem Margins.seeded_weak (p : Margins d) (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hd : 0 ≤ d) (hk : 1 ≤ K) (ht : K ≤ T) :
    IID.seededValue ν K (T+1) ≤ IID.seededValue ν K T :=
  (p.seeded_strict ν hd hk ht).le

end
end Prophet58.Support

