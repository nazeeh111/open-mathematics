import Comparison.EncounterMin

/-!
A bounded value coordinate for the signed comparison. The marginal
value of one more observation, in units of the mean, is always between
zero and one. Its two continuations are on opposite sides. A comparison
on this interval may use charges of either sign.
-/

namespace Prophet58.Encounter
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600

def level (L : Law) (j b : ℕ) := gain L j b / mean L

theorem step_gain (L : Law) (j b : ℕ) :
    gain L (j+1) (b+1) = inc L (j+b+1) (j+1) ∧
    gain L j (b+1) = inc L (j+b) j ∧
    gain L (j+1) b = inc L (j+b) (j+1) := by
  unfold gain inc
  rw [show j+1+(b+1)=j+b+1+1 by omega,show j+(b+1)=j+b+1 by omega,
    show j+1+b=j+b+1 by omega]
  simp only [Nat.add_sub_cancel,and_self]

theorem order (L : Law) (j b : ℕ) :
    level L j (b+1) ≤ level L (j+1) (b+1) ∧
    level L (j+1) (b+1) ≤ level L (j+1) b := by
  obtain ⟨e,f,g⟩ := step_gain L j b
  have a := between L (j+b) j (ordered L (j+b) j)
  unfold level
  rw [e,f,g]
  exact ⟨div_le_div_of_nonneg_right a.1 L.positive.le,
    div_le_div_of_nonneg_right a.2 L.positive.le⟩

theorem left (L : Law) (b : ℕ) : level L 0 b = 0 := by
  have g (n : ℕ) : online L n 0 = 0 := by cases n <;> rfl
  simp [level,gain,g]

theorem right (L : Law) (j : ℕ) : level L (j+1) 0 = 1 := by
  have e := full L j (j+1) (by omega)
  rw [level,gain,Nat.add_zero,Nat.add_sub_cancel]
  exact (congrArg (· / mean L) e).trans (div_self L.positive.ne')

theorem extent (L : Law) (j b : ℕ) : level L j b ∈ Icc (0:ℝ) 1 := by
  induction j generalizing b with
  | zero => rw [left]; exact ⟨le_rfl,zero_le_one⟩
  | succ j h =>
    induction b with
    | zero => rw [right]; exact ⟨zero_le_one,le_rfl⟩
    | succ b hb =>
      have e := order L j b
      exact ⟨(h (b+1)).1.trans e.1,e.2.trans hb.2⟩

def localCost (m b : ℕ) (p x y z d : ℝ) :=
  p*((b:ℝ)+1-takeMass m d)*(y-x) +
    (1-p)*(passMass m d-b)*(z-y)

theorem in_units (L : Law) (m j b : ℕ) (p d : ℝ) :
    edge L j b p (takeMass m d) (passMass m d) =
      mean L * localCost m b p (level L j (b+1)) (level L (j+1) (b+1))
        (level L (j+1) b) d := by
  unfold level localCost edge
  have t : mean L ≠ 0 := (show 0 < mean L from L.positive).ne'
  field_simp [t]
  ring

/-- The order hypothesis is the only constraint on the marginal values
in this certificate. The split may depend on all three of them. -/
structure Barrier (M : ℕ) (cap : ℝ) (fee : ℝ → ℝ) (V : ℕ → ℕ → ℝ → ℝ) : Prop where
  full : ∀ b, 0 ≤ V 0 b 0
  forced : ∀ j, 0 ≤ V (j+1) 0 1
  step : ∀ j b, b < M+2 → ∀ p : ℝ, 0 < p → p ≤ cap → p < 1 →
    ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 1 →
      ∃ d ∈ Icc (0:ℝ) 1,
        localCost M b p x y z d + mix p (V j (b+1) x) (V (j+1) b z) ≤
          V (j+1) (b+1) y + fee p

variable {k m j b : ℕ} {cap c : ℝ} {t : Tree}
  {fee : ℝ → ℝ} {V : ℕ → ℕ → ℝ → ℝ}

theorem Barrier.bound (u : Barrier m cap fee V) (L : Law)
    (f : Fits j b t)
    (e : Valid (m+2:ℝ) cap (feedback m) b c t) (bm : b ≤ m+2) :
    bill L m t j b ≤ mean L * (V j b (level L j b) + sumFee fee t) := by
  induction e generalizing j with
  | full =>
    cases f
    rw [bill,sumFee,add_zero,left]
    exact mul_nonneg L.positive.le (u.full _)
  | forced =>
    cases f
    rw [bill,sumFee,add_zero,right]
    exact mul_nonneg L.positive.le (u.forced _)
  | @step b y p w s r _ _ pl pu po _ _ vs vr hi hj =>
    cases f with
    | @step j _ _ _ _ _ _ fs fr =>
      have s := hi fs bm
      have q := hj fr (by omega)
      have o := order L j b
      obtain ⟨d',in₀,cost⟩ := u.step j b (by omega) p pl pu po
        _ _ _ (extent L j (b+1)).1 o.1 o.2 (extent L (j+1) b).2
      have w := (winner L m j b (p:=p) ⟨pl.le,po.le⟩ in₀).2
      rw [in_units L m j b p d'] at w
      have loc := w.trans (mul_le_mul_of_nonneg_left
        (le_sub_iff_add_le.mpr cost) L.positive.le)
      rw [bill,Nat.add_sub_cancel,Nat.add_sub_cancel,sumFee]
      refine (add_le_add loc (mix_mono pl.le po.le s q)).trans ?_
      unfold mix
      exact le_of_eq (by ring)

theorem Barrier.transfer (a : Calibration k m) (u : Barrier m a.p fee V)
    {saving : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, V (k+1) (m+2) x + sumFee fee a.t ≤
      deficit a.t-saving) :
    Affordable k m (val (k+1) (k+m+3)) saving a.J := by
  apply affordable a
  intro L
  exact (u.bound L a.fit a.valid le_rfl).trans
    (mul_le_mul_of_nonneg_left (h _ (extent L _ _)) L.positive.le)

#print axioms Barrier.transfer
end
end Prophet58.Encounter
