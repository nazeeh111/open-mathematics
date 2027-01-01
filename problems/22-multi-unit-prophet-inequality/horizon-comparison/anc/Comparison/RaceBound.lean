import Comparison.RaceMeeting

/-! Test one function per pass budget. In contrast to a bound on each
history separately, y is a column tail of the visitation probabilities.
The point y is shared by the two inequalities. -/
namespace Prophet58.Race
open Set MeasureTheory Encounter IID
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 7000

variable {k m i b : ℕ} {p y : Field} {t : Tree}
    {V : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {C s : ℝ}

def Step (m b : ℕ) (F A B : ℝ → ℝ) :=
  ∀ u ∈ Ioo (0:ℝ) 1, ∀ Y S Q : ℝ, 0 ≤ Q → 0 ≤ S → Q ≤ Y → Y+S ≤ 1 →
    S*(1-u)=Q*u → ∃ d ∈ Icc (0:ℝ) 1,
    B (Y+S) + S*((b:ℝ)+1-takeMass m d) ≤ A Y + Y*F u ∧
    A (Y-Q) + Q*(passMass m d-b) ≤ A Y + Q*F u

structure Test (m : ℕ) (F : ℝ → ℝ) (V : ℕ → ℝ → ℝ) (C : ℝ) : Prop where
  charge : Charge F
  zero : ∀ b < m+2, 0 ≤ V b 0
  finish : 0 ≤ V (m+2) 1
  cap : ∀ x ∈ Icc (0:ℝ) 1, V 0 x ≤ C
  local_check : ∀ b < m+2, Step m b F (V b) (V (b+1))

def cost (k m : ℕ) (p y : Field) (F : ℝ → ℝ) (V : ℕ → ℝ → ℝ) : Field :=
  fun i b => V b (y i b) + purse (k+1) (m+2) p y F i b

theorem Test.cover (c : Test m F V C) (h : Shape (k+1) (m+2) p)
    (g : Plan (k+1) (m+2) p y) :
    Covers k m y (cost k m p y F V) := by
  refine ⟨?_,?_,?_⟩
  · intro b e
    rw [cost,g.side]
    exact add_nonneg (c.zero b e) (g.cash h c.charge _ _)
  · intro i e
    rw [cost,g.top _ e]
    exact add_nonneg c.finish (g.cash h c.charge _ _)
  intro i hi b hb
  obtain ⟨a,q⟩ := g.branches hi hb
  have p₀ := g.mass hi hb
  have ql : skips y i b ≤ y i b :=
    sub_le_self _ (g.unit _ hi _ hb.le).1
  have su : y i b + takes y i b = y i (b+1) := by unfold takes; ring
  have qv : y i b - skips y i b = y (i+1) b := by unfold skips;ring
  obtain ⟨d,hd,v,w⟩ := c.local_check b hb _ (h.live _ hi _ hb) (y i b)
    (takes y i b) (skips y i b) p₀.1 p₀.2.1 ql
    (su.le.trans (g.unit _ hi.le _ hb).2) (by rw [a,q];ring)
  rw [su] at v
  rw [qv] at w
  refine ⟨d,hd,?_ ,?_⟩
  · unfold cost
    linarith only [v,g.column h c.charge hi hb]
  unfold cost
  linarith only [w,g.row h c.charge hi hb]

theorem Test.bound (c : Test m F V C) (h : Shape (k+1) (m+2) p)
    (a : Runs p (k+1) (m+2) t) (L : Law) :
    bill L m t (k+1) (m+2) ≤ mean L * (C + sumFee (fee F) t) := by
  have g := ordered (K:=k+1) (M:=m+2) (p:=p)
    (fun i hi j hj => Ioo_subset_Icc_self (h.live _ hi _ hj))
  apply ((c.cover h g).settle h g a L).trans
  apply mul_le_mul_of_nonneg_left _ L.positive.le
  rw [cost,g.total,a.labels,← g.reward (recurses _ _)]
  exact add_le_add (c.cap _ (g.unit _ (by omega) _ (by omega))) le_rfl

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem Test.pay (c : Test m F V C) (q : Calibration k m)
    (a : Runs p (k+1) (m+2) q.t) (h : Shape (k+1) (m+2) p) (u : 0 ≤ s)
    (d : C+sumFee (fee F) q.t ≤ deficit q.t-s) :
    s / (((m:ℝ)+2)*((k:ℝ)+m+2)) ≤
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  apply seeded ν ν' q _ u
  apply affordable q
  intro L
  exact (c.bound h a L).trans (mul_le_mul_of_nonneg_left d L.positive.le)

theorem Test.gap (c : Test m F V C) (u : 0 ≤ s)
    (d : ∀ q : Calibration k m, C+sumFee (fee F) q.t < deficit q.t-s) :
    s / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  obtain ⟨q,p,a,h⟩ := choose_plan k m
  let ε := deficit q.t-s-(C+sumFee (fee F) q.t)
  have e : 0 < ε := sub_pos.mpr (d q)
  apply lt_of_lt_of_le (div_lt_div_of_pos_right (lt_add_of_pos_right s e) (by positivity))
  exact c.pay ν ν' q a h (add_nonneg u e.le) (by unfold ε; linarith)

#print axioms Test.bound
#print axioms Test.gap
end
end Prophet58.Race
