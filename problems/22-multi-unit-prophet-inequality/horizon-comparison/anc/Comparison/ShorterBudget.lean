import Comparison.FromClock

/-! We may also use a table below its reference pass budget if we
keep its original charge function. Only decisions with increasing
mean level are needed. At their minimizing split, the cost increases
with the total pass budget when the remaining budget is fixed. -/
namespace Prophet58.Encounter
open Set MeasureTheory IID
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 6100

variable {m n b k : ℕ} {A E p x y z d : ℝ} {fee : ℝ → ℝ} {V : ℕ → ℝ → ℝ}

theorem profit_at (m : ℕ) (a : 0 ≤ A) (e : A < E) :
    profit m A E (splitAt A E) = E*(A/E)^(m+2) := by
  let t := A/E
  have v : A = E*t := (mul_div_cancel₀ A (a.trans_lt e).ne').symm
  rw [splitAt,if_pos e]
  change profit m A E t = E*t^(m+2)
  rw [v]
  unfold profit takeMass passMass
  rw [pow_succ t (m+1)]
  ring

theorem profit_domination (mn : m ≤ n) (a : 0 ≤ A) (e : A < E) (r : d ∈ Icc (0:ℝ) 1) :
    profit n A E d ≤ profit m A E (splitAt A E) := by
  have ep := a.trans_lt e
  refine (max_profit n a ep.le r).trans ?_
  rw [profit_at n a e,profit_at m a e]
  apply mul_le_mul_of_nonneg_left _ ep.le
  have pos := div_nonneg a ep.le
  have top := (div_le_one ep).mpr e.le
  induction n,mn using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    rw [show i+1+2=i+2+1 by omega,pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg pos _) top).trans ih

theorem Rising.trim (w : Rising n fee V) (mn : m ≤ n) : Rising m fee V := by
  refine ⟨w.base,w.forced,w.charges,fun b h => w.later b (by omega),
    fun b h => w.concave b (by omega),?_⟩
  intro b h p hp x y z l a c u f
  obtain ⟨d,hd,q⟩ := w.test b (by omega) p hp x y z l a c u f
  have pos := mul_nonneg hp.1.le (sub_nonneg.mpr a)
  have lt : p*(y-x) < (1-p)*(z-y) := by unfold mix at f;linarith only [f]
  refine ⟨splitAt (p*(y-x)) ((1-p)*(z-y)),range pos,?_⟩
  have g := profit_domination mn pos lt hd
  unfold localCost at q ⊢
  unfold profit at g
  linarith only [g,q]

theorem Rising.short_cap (w : Rising n fee V) (mn : m ≤ n)
    (hx : x ∈ Icc (0:ℝ) 1) : V (m+2) x ≤ V (n+2) x := by
  have h : ∀ j : ℕ, m+2 ≤ j → j ≤ n+2 → V (m+2) x ≤ V j x := by
    intro j lo hi
    induction j,lo using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (w.later j hi x hx)
  exact h (n+2) (by omega) le_rfl

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem Rising.short_gap (w : Rising n fee V) (mn : m ≤ n)
    (C : Calibration k m) {saving : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, V (n+2) x + sumFee fee C.t ≤ deficit C.t-saving)
    (e : 0 ≤ saving) :
    saving / (((m:ℝ)+2)*((k:ℝ)+m+2)) ≤
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) :=
  (w.trim mn).comparison ν ν' C
    (fun x hx => (add_le_add (w.short_cap mn hx) le_rfl).trans (h x hx)) e

#print axioms Rising.short_gap
end
end Prophet58.Encounter
