import Comparison.Quote
import Comparison.Apply

/-! Reduce the comparison of the two optimized ratios to a cover by
certificates. The two applications below keep the qualitative and
quantitative requirements separate. -/
namespace Prophet58.Support
open Channel

structure Certificate where
  reg : Region
  tag : Tariffs
  quoteData : Quote
  initial : ℕ
  rows : List Slice

def Certificate.valid (c : Certificate) (δ : ℕ) : Bool :=
  c.quoteData.good c.reg c.tag δ &&
  Path.valid c.reg c.tag c.quoteData.height c.initial c.rows

def Region.contains (r : Region) (K M : ℕ) : Prop :=
  r.band.low ≤ K ∧ K ≤ r.band.high ∧ r.B ≤ M ∧ M ≤ r.L+1

noncomputable section

variable {c : Certificate} {s k m K n : ℕ} {d : ℝ}

theorem Certificate.sound (ok : c.valid s = true) (e : 1/d ≤ (s:ℝ)/S)
    (h : c.reg.contains (k+1) (m+2)) : Quote.Paid d k m := by
  simp only [valid,Bool.and_eq_true] at ok
  exact Quote.paid ok.2 ok.1 e h.1 h.2.1 h.2.2.1 h.2.2.2

/-- This form permits separate proofs for different subregions and
arbitrary overlap. -/
def Covers (s : ℕ) : Prop := ∀ k m, Residual k m →
  ∃ c : Certificate, c.valid s = true ∧ c.reg.contains (k+1) (m+2)

theorem Covers.paid (a : Covers s) (e : 1/d ≤ (s:ℝ)/S) : Weighted d := by
  intro k m r
  obtain ⟨c,ok,u⟩ := a k m r
  exact Certificate.sound ok e u

/-- Lean uses zero for division by zero. In the zero-saving case we
use it only to request a lower bound of zero on the cost margin. -/
theorem Covers.positive (a : Covers 0) : Margins 0 :=
  (a.paid (d:=0) (by simp)).margins

theorem Covers.weak (a : Covers 0) (hk : 1 ≤ K) (ht : K ≤ n) :
    IID.ratioInf K (n+1) ≤ IID.ratioInf K n :=
  a.positive.weak le_rfl hk ht

theorem Covers.strict (a : Covers 0) (hk : 1 ≤ K) (ht : K ≤ n) :
    IID.ratioInf K (n+1) < IID.ratioInf K n :=
  a.positive.strict le_rfl hk ht

theorem Covers.quantitative (a : Covers 2500) : Margins 400 :=
  (a.paid (d:=400) (by norm_num [S])).margins

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : MeasureTheory.Measure Ω) (ν' : MeasureTheory.Measure Ω')
    [MeasureTheory.IsProbabilityMeasure ν] [MeasureTheory.IsProbabilityMeasure ν']

theorem Covers.seeded_weak (a : Covers 0) (hk : 1 ≤ K) (ht : K ≤ n) :
    IID.seededValue ν' K (n+1) ≤ IID.seededValue ν K n :=
  (a.positive.independent_strict ν ν' le_rfl hk ht).le

theorem Covers.seeded_strict (a : Covers 0) (hk : 1 ≤ K) (ht : K ≤ n) :
    IID.seededValue ν' K (n+1) < IID.seededValue ν K n :=
  a.positive.independent_strict ν ν' le_rfl hk ht

theorem Covers.seeded_gap (a : Covers 2500) (hk : 1 ≤ K) (ht : K ≤ n) :
    1/(400*(n:ℝ))*Real.sqrt (K/(((n:ℝ)+1)*((n:ℝ)+1-K))) <
      IID.seededValue ν K n - IID.seededValue ν' K (n+1) :=
  a.quantitative.independent_bound ν ν' le_rfl hk ht

end
end Prophet58.Support

