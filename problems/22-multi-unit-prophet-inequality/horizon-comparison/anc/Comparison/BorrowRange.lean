import Comparison.Borrow
import Comparison.CapacityModel

/-! Change the price of time and the unit of capacity in the same
comparison. The charge discount, if any, comes from the actual game.
The two scalar comparisons use only its lower pass budget. -/
namespace Prophet58.Capacity
open MeasureTheory IID Channel Affine Encounter.Wait Encounter.Wait.Integer
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 7100

variable {k m n r j P Q : ℕ} {A B L U s F μ θ Z : ℝ}
  {g : Grid} {h z : ℤ} {start : StartData} {X : List Block} {ls : List Interval}

theorem discounted (v : Calibration k m) (hk : 4 ≤ k+1) (hm : 4 ≤ m+2)
    (deg : j ≤ m+1) (high : θ ≤ 1)
    (tail : θ = 0 ∨ θ ≤ Calibration.betaTail (k+j+1) (m+1-j) v.p) :
    sumFee (pay j) v.t ≤ (1-θ) *
      ((1-Moment.estimate (k+1) (m+2)/(k+1))*moment k m j) := by
  have z := (moment_positive k m j).le
  have cap := mul_le_mul_of_nonneg_right (Support.val_cap v hk hm) z
  rcases tail with t|t
  · rw [t,sub_zero,one_mul]
    exact (pay_bound v deg).trans cap
  have vv : 0 ≤ val (k+1) (k+m+3) :=
    val_lower (fun R => div_nonneg (online_nonnegative _ _ _)
      (R.positive.le.trans (prophet_min R _ _)))
  exact (pay_truncated v deg).trans
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left t 1) (mul_nonneg vv z)).trans
      ((mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr high)).trans_eq (mul_comm _ _)))

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem Span.shortened
    (c : Span (r+1) ((g.μ/g.S)*Z^g.j*(1-θ)) Q (money g h z) s A B L U g.j)
    (b : Budget g r n) (e : Integer.valid g start h z X ls = true)
    (kl : A ≤ (k:ℝ)+1) (ku : (k:ℝ)+1 ≤ B) (hk : 5 ≤ k+1)
    (p : 18 ≤ Q) (pm : Q ≤ m+2) (deg : g.j+1 ≤ Q) (sp : 0 ≤ s)
    (mn : m ≤ n) (zp : 0 ≤ Z) (zm : (n:ℝ)+2 ≤ ((m:ℝ)+2)*Z) (high : θ ≤ 1)
    (tail : ∀ w : Calibration k m, money g h z < deficit w.t →
      θ = 0 ∨ θ ≤ Calibration.betaTail (k+g.j+1) (m+1-g.j) w.p) :
    size (k+1) (m+2)*s / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  obtain ⟨v⟩ := calibration k m
  obtain ⟨a,w⟩ := change_reference b e k
  have nn := div_nonneg b.size.mp b.size.sp.le
  have disc := sub_nonneg.mpr high
  have q := mul_nonneg (mul_nonneg nn (pow_nonneg zp g.j)) disc
  have cap := c.settle q kl ku hk p pm deg sp
  rw [mul_one,one_mul] at cap
  have d := Moment.verified_bound (by omega : 4 ≤ k+1) (by omega : 4 ≤ m+2) v
  have seq := mul_nonneg (size_pos (by positivity : 0 < (k:ℝ)+1)
    (by positivity : 0 < (m:ℝ)+2)).le sp
  have rate := estimate_cap (show 4 ≤ (k:ℝ)+1 by exact_mod_cast (by omega : 4 ≤ k+1))
    (show 0 < (m:ℝ)+2 by positivity)
  have cost := mul_nonneg rate (moment_positive k m g.j).le
  have init : 0 ≤ Support.factor (k+1) (n+2) (inUnits r k g.j (g.μ/g.S)) g.j := by
    unfold Support.factor inUnits
    positivity
  have f := short_price k r zm nn disc g.j
  have cash : money g h z < deficit v.t := by
    have u := mul_nonneg ((mul_nonneg init disc).trans f) cost
    linarith only [u,cap,d,seq]
  have paid := mul_le_mul_of_nonneg_left
    (discounted v (by omega) (by omega) (by omega) high (tail v cash)) init
  rw [← mul_assoc] at paid
  have due := paid.trans (mul_le_mul_of_nonneg_right f cost)
  apply a.short_comparison ν ν' w mn v seq
  rw [Support.total_price,div_one]
  linarith only [due,cap,d]

theorem across (l : 2 ≤ Q) (u : Q ≤ P) (h : Q ≤ m+2) :
    (↑(max m (P-2)) : ℝ)+2 ≤ ((m:ℝ)+2)*(P/Q) := by
  have v : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have a : (Q:ℝ) ≤ P := by exact_mod_cast u
  have b : (Q:ℝ) ≤ m+2 := by exact_mod_cast h
  rw [← mul_div_assoc,le_div_iff₀ v]
  rcases le_total (P-2) m with e|e
  · rw [max_eq_left e]
    exact mul_le_mul_of_nonneg_left a (by positivity)
  rw [max_eq_right e]
  have r : (↑(P-2:ℕ):ℝ)+2 = (P:ℝ) := by exact_mod_cast (show P-2+2=P by omega)
  rw [r,mul_comm (P:ℝ)]
  exact mul_le_mul_of_nonneg_right b (by positivity)

theorem Table.reuse {K T : ℕ} {s₀ A₀ B₀ L₀ U₀ : ℝ}
    (old : Table g r P h z s₀ A₀ B₀ L₀ U₀)
    (e : Integer.valid g start h z X ls = true)
    (c : Span (r+1) ((g.μ/g.S)*((P:ℝ)/Q)^g.j) Q (money g h z) s A B L U g.j)
    (kl : A ≤ (K:ℝ)) (ku : (K:ℝ) ≤ B) (hk : 5 ≤ K) (sp : 0 ≤ s)
    (q : 18 ≤ Q) (deg : g.j+1 ≤ Q) (u : Q ≤ P) (qm : Q ≤ T+1-K) :
    s * Real.sqrt ((K:ℝ)/(((T:ℝ)+1)*((T:ℝ)+1-K))) / T <
      value ν K T - value ν' K (T+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, K=k+1 := ⟨K-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, T=k+m+2 := ⟨T-k-2,by omega⟩
  rw [Nat.cast_succ] at kl ku
  let n := max m (P-2)
  have b : Budget g r n := by
    refine ⟨Integer.units old.units,old.choices,?_,?_⟩
    · rw [old.reference];exact_mod_cast old.index
    rw [old.reference]
    exact_mod_cast (show P ≤ n+2 by unfold n;omega)
  apply to_scale ν ν'
  refine Span.shortened ν ν' (θ:=0) (Z:=(P:ℝ)/Q) (Q:=Q) (L:=L) (U:=U) ?_
    b e kl ku hk q (by omega) deg sp (le_max_left _ _) (by positivity)
    (across (by omega) u (by omega)) zero_le_one (fun _ _ => Or.inl rfl)
  simpa only [sub_zero,mul_one] using c

#print axioms Span.shortened
#print axioms Table.reuse
end
end Prophet58.Capacity
