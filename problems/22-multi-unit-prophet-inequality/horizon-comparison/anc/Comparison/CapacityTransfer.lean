import Comparison.CapacityRange

/-! Apply the two endpoint inequalities to the original seeded
infima. The reference capacity only fixes the units of the table. -/
namespace Prophet58.Capacity
open MeasureTheory IID Channel Affine Encounter.Wait Encounter.Wait.Integer
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6200

variable {K M s L U A B μ F : ℝ} {k m r j P : ℕ}

theorem estimate_cap (l : 4 ≤ K) (h : 0 < M) :
    0 ≤ 1 - Moment.estimate K M/K := by
  have kp : 0 < K := by linarith only [l]
  have d := size_pos kp h
  have t := Margin.half_rate l h
  have v : Moment.target (size K M/M) (size K M/K) ≤ 1 := by
    have a := div_nonneg d.le h.le
    have b := div_nonneg d.le kp.le
    unfold Moment.target
    linarith only [t,mul_nonneg b b,mul_nonneg a b,mul_nonneg a a]
  apply sub_nonneg.mpr
  rw [div_le_iff₀ kp]
  change size K M * Moment.target (size K M/M) (size K M/K) ≤ 1*K
  have z := (div_le_iff₀ kp).mp t
  linarith only [mul_le_mul_of_nonneg_left v d.le,z,kp]

theorem price_cost (q : 0 ≤ μ) (pm : P ≤ m+2) (deg : j+1 ≤ P) (r k : ℕ) :
    Support.factor (k+1) (m+2) (inUnits r k j μ) j * moment k m j ≤
      ((k:ℝ)+1) * unitPrice (r+1) μ P (k+1) j := by
  have n : 0 ≤ inUnits r k j μ := by unfold inUnits;positivity
  have bound := Dilation.weighted_moment (by omega : 0 < k+1)
    (le_refl (k+1)) pm deg
  rw [← price_identity deg]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bound n)
  unfold Support.factor Channel.coeff
  ring

theorem Span.settle (c : Span (r+1) μ P F s A B L U j)
    (q : 0 ≤ μ) (a : A ≤ (k:ℝ)+1) (b : (k:ℝ)+1 ≤ B)
    (hk : 5 ≤ k+1) (h : 18 ≤ P) (pm : P ≤ m+2) (deg : j+1 ≤ P) (sp : 0 ≤ s) :
    F*1 + Support.factor (k+1) (m+2) (inUnits r k j μ) j *
      ((1-Moment.estimate (k+1) (m+2)/(k+1))*moment k m j) ≤
      1*(Moment.estimate (k+1) (m+2)-size (k+1) (m+2)*s) := by
  have u : 5 ≤ (k:ℝ)+1 := by exact_mod_cast hk
  have d : (j:ℝ) < P := by exact_mod_cast (by omega : j < P)
  have v := c.later (by positivity) q d a b u (by exact_mod_cast h)
    (show (P:ℝ) ≤ m+2 by exact_mod_cast pm) sp
  have z := estimate_cap (by linarith only [u] : 4 ≤ (k:ℝ)+1)
    (show 0 < (m:ℝ)+2 by positivity)
  have w := mul_le_mul_of_nonneg_left (price_cost q pm deg r k) z
  rw [mul_one,one_mul,mul_left_comm (Support.factor _ _ _ _)]
  refine le_trans (add_le_add le_rfl w) (le_trans (le_of_eq ?_) v)
  have kp : 0 < (k:ℝ)+1 := by positivity
  field_simp
  ring

structure Table (g : Grid) (r P : ℕ) (h z : ℤ) (s A B L U : ℝ) : Prop where
  units : g.good = true
  choices : (g.K:ℝ)=r+1
  reference : (g.P:ℝ)=P
  index : g.n+1 ≤ P
  degree : g.j+1 ≤ P
  low : 18 ≤ P
  saving : 0 ≤ s
  ends : Span (r+1) (g.μ/g.S) P (money g h z) s A B L U g.j

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
  {g : Grid} {h z : ℤ} {start : StartData} {X : List Block} {ls : List Interval}

theorem Table.gap (q : Table g r P h z s A B L U)
    (e : Integer.valid g start h z X ls = true)
    (a : A ≤ (k:ℝ)+1) (b : (k:ℝ)+1 ≤ B) (hk : 5 ≤ k+1) (pm : P ≤ m+2) :
    size (k+1) (m+2)*s / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  have us := Integer.units q.units
  have budget : Budget g r m := by
    refine ⟨us,q.choices,?_,?_⟩
    · rw [q.reference];exact_mod_cast q.index
    rw [q.reference]
    exact_mod_cast pm
  obtain ⟨line,w⟩ := change_reference budget e k
  have d := q.degree
  have l := q.low
  have n := div_nonneg us.mp us.sp.le
  exact line.original ν ν' w (by omega) (by omega) (by omega)
    (mul_nonneg (size_pos (by positivity) (by positivity)).le q.saving)
    (q.ends.settle n a b hk l pm q.degree q.saving)

theorem Table.strict (q : Table g r P h z s A B L U)
    (e : Integer.valid g start h z X ls = true)
    (a : A ≤ (k:ℝ)+1) (b : (k:ℝ)+1 ≤ B) (hk : 5 ≤ k+1) (pm : P ≤ m+2) :
    seededValue ν' (k+1) (k+m+3) < seededValue ν (k+1) (k+m+2) := by
  exact sub_pos.mp (lt_of_le_of_lt
    (div_nonneg (mul_nonneg (size_pos (by positivity) (by positivity)).le q.saving)
      (by positivity)) (q.gap ν ν' e a b hk pm))

#print axioms Table.gap
#print axioms Table.strict
end
end Prophet58.Capacity
