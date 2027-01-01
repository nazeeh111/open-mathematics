import Comparison.Lift

/-! Propagate a witness below the true level along the whole calibrated
tree. At the root its coefficient vanishes exactly. -/
namespace Prophet58.Encounter
open Set MeasureTheory IID
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

variable {k m j b : ℕ} {cap c : ℝ} {t : Tree}
  {fee : ℝ → ℝ} {V : ℕ → ℝ → ℝ}

theorem Rising.bound (u : Rising m fee V) (L : Law)
    (f : Fits j b t)
    (e : Valid (m+2:ℝ) cap (feedback m) b c t) (bm : b ≤ m+2) :
    ∃ a ∈ Icc (0:ℝ) (level L j b),
      bill L m t j b ≤ mean L * (lowered m b V (level L j b) a + sumFee fee t) := by
  induction e generalizing j with
  | full =>
    cases f
    refine ⟨0,⟨le_rfl,(extent L _ _).1⟩,?_⟩
    rw [bill,sumFee,add_zero,left,lowered,sub_self,mul_zero,sub_zero]
    exact mul_nonneg L.positive.le (u.base _)
  | forced =>
    cases f
    refine ⟨1,⟨zero_le_one,by rw [right]⟩,?_⟩
    rw [bill,sumFee,add_zero,right,lowered,sub_self,mul_zero,sub_zero]
    exact mul_nonneg L.positive.le u.forced
  | @step b y p w s r _ _ pl pu po _ _ vs vr hi hj =>
    cases f with
    | @step j _ _ _ _ _ _ fs fr =>
      obtain ⟨a,al,ah⟩ := hi fs bm
      obtain ⟨c,cl,ch⟩ := hj fr (by omega)
      have o := order L j b
      obtain ⟨v,hv,d,hd,cost⟩ :=
        u.move (b:=b) (by omega) ⟨pl,po⟩ al cl o.1 o.2 (extent L (j+1) b).2
      refine ⟨v,hv,?_⟩
      have w := (winner L m j b (p:=p) ⟨pl.le,po.le⟩ hd).2
      rw [in_units L m j b p d] at w
      have loc := w.trans (mul_le_mul_of_nonneg_left
        (le_sub_iff_add_le.mpr cost) L.positive.le)
      rw [bill,Nat.add_sub_cancel,Nat.add_sub_cancel,sumFee]
      refine (add_le_add loc (mix_mono pl.le po.le ah ch)).trans ?_
      unfold mix
      exact le_of_eq (by ring)

theorem Rising.transfer (u : Rising m fee V) (C : Calibration k m)
    {saving : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, V (m+2) x + sumFee fee C.t ≤
      deficit C.t-saving) :
    Affordable k m (val (k+1) (k+m+3)) saving C.J := by
  apply affordable C
  intro L
  obtain ⟨x,hx,v⟩ := u.bound L C.fit C.valid le_rfl
  have f : lowered m (m+2) V (level L (k+1) (m+2)) x = V (m+2) x := by
    unfold lowered
    push_cast
    ring
  rw [f] at v
  exact v.trans (mul_le_mul_of_nonneg_left (h x ⟨hx.1,hx.2.trans (extent L _ _).2⟩)
    L.positive.le)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem Rising.comparison (u : Rising m fee V) (C : Calibration k m)
    {saving : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, V (m+2) x + sumFee fee C.t ≤
      deficit C.t-saving) (e : 0 ≤ saving) :
    saving / (((m:ℝ)+2)*((k:ℝ)+m+2)) ≤
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) :=
  seeded ν ν' C (u.transfer C h) e

#print axioms Rising.comparison
end
end Prophet58.Encounter
