import Comparison.LawClock

/-! Enclosing a whole half-line uses one lower bound on the scale,
one lower bound on the stopped loss and one bound on the price moment.
The normalized requested saving may be zero. -/
namespace Prophet58.Encounter.Wait.Integer
open Set MeasureTheory IID Channel Affine
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 6800

variable {g : Grid} {k m P a b c : ℕ} {h z : ℤ} {s : ℝ}

def baseSize (a : ℕ) := (a:ℝ)/S
def lower (c : ℕ) := (c:ℝ)/S
def rate (K c a : ℕ) := 1-lower c*((a:ℝ)/(S*(K:ℝ)))
def chargeBound (g : Grid) (K P : ℕ) := (g.μ:ℝ)/g.S * Dilation.price P K (g.j+1)

structure Account (g : Grid) (k P a b c : ℕ) (h z : ℤ) (s : ℝ) : Prop where
  valid : g.good = true
  selections : (g.K:ℝ)=k+1
  reference : (g.P:ℝ)=P
  index : g.n+1 ≤ P
  allowed : Support.allow (k+1) P a b c = true
  degree : g.j+1 ≤ P
  saving : 0 ≤ s
  small : s ≤ lower c
  nonneg : 0 ≤ rate (k+1) c a
  cap : money g h z + rate (k+1) c a * chargeBound g (k+1) P ≤
    baseSize a * (lower c - s)

theorem Account.budget (q : Account g k P a b c h z s) (pm : P ≤ m+2) :
    Budget g k m := by
  refine ⟨units q.valid,q.selections,?_,?_⟩
  · rw [q.reference];exact_mod_cast q.index
  rw [q.reference]
  exact_mod_cast pm

theorem Account.settle (q : Account g k P a b c h z s) (pm : P ≤ m+2) :
    money g h z + Support.factor (k+1) (m+2) (g.μ/g.S) g.j *
      ((1-Moment.estimate (k+1) (m+2)/(k+1))*moment k m g.j) ≤
      Moment.estimate (k+1) (m+2)-size (k+1) (m+2)*s := by
  have hk : (5:ℝ) ≤ k+1 := by
    have u := q.allowed
    simp only [Support.allow,decide_eq_true_eq] at u
    exact_mod_cast u.1
  have hp : (P:ℝ) ≤ m+2 := by exact_mod_cast pm
  have kp : (0:ℝ) < k+1 := by positivity
  have up := units q.valid
  have u := (div_nonneg up.mp up.sp.le)
  have mp := moment_positive k m g.j
  have a₀ := Support.allow_estimate q.allowed hk
    (by push_cast;exact le_rfl) hp
  obtain ⟨t,w⟩ := Support.allow_bounds q.allowed hk (by push_cast;exact le_rfl) hp
  have base : baseSize a ≤ size (k+1) (m+2) := by
    unfold baseSize
    rw [Nat.cast_succ,← div_div] at w
    exact (div_le_div_iff_of_pos_right kp).mp w
  have price :
      Support.factor (k+1) (m+2) (g.μ/g.S) g.j * moment k m g.j ≤
        chargeBound g (k+1) P := by
    have v := Dilation.weighted_moment (by omega : 0 < k+1)
      (le_refl (k+1)) pm q.degree
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left v u)
    unfold Support.factor Channel.coeff
    ring
  have l : 0 ≤ Support.factor (k+1) (m+2) (g.μ/g.S) g.j * moment k m g.j := by
    apply mul_nonneg _ mp.le
    unfold Support.factor
    exact mul_nonneg (div_nonneg u (by positivity)) (by positivity)
  have v := (mul_le_mul_of_nonneg_right a₀ l).trans
    (mul_le_mul_of_nonneg_left price q.nonneg)
  have k₀ := mul_le_mul base (sub_le_sub t (le_refl s))
    (sub_nonneg.mpr q.small) (size_pos kp (by positivity : (0:ℝ)<m+2)).le
  rw [mul_left_comm (Support.factor _ _ _ _)]
  refine (add_le_add (le_refl _) v).trans (q.cap.trans (k₀.trans_eq ?_))
  rw [mul_sub]
  rfl

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {start : StartData} {X : List Block} {ls : List Interval}

theorem Account.gap (q : Account g k P a b c h z s)
    (e : Integer.valid g start h z X ls = true) (pm : P ≤ m+2) :
    size (k+1) (m+2)*s / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  have u := q.allowed
  simp only [Support.allow,decide_eq_true_eq] at u
  have d := q.degree
  exact Integer.original ν ν' (q.budget pm) e (by omega) (by omega) (by omega)
    (mul_nonneg (size_pos (by positivity) (by positivity)).le q.saving) (q.settle pm)

theorem Account.strict (q : Account g k P a b c h z s)
    (e : Integer.valid g start h z X ls = true) (pm : P ≤ m+2) :
    seededValue ν' (k+1) (k+m+3) < seededValue ν (k+1) (k+m+2) := by
  exact sub_pos.mp (lt_of_le_of_lt
    (div_nonneg (mul_nonneg (size_pos (by positivity) (by positivity)).le q.saving)
      (by positivity)) (q.gap ν ν' e pm))

#print axioms Account.gap
#print axioms Account.strict
end
end Prophet58.Encounter.Wait.Integer
