import Prophet58.MarginBounds

/-! What must be established locally on a rectangle. The predicate
contains only scalar inequalities, a beta integral, and an affine
program. There is no law, policy, extremizer or calibration input. -/
namespace Prophet58.Margin
noncomputable section
open Set Threshold Calibration Affine

def Box.witness (x : Box) : Prop :=
  ∃ (a q c : ℝ) (B H : ℝ → ℝ) (D : ℕ → Samples),
    Program x.t D a q B ∧ (D x.t).atMost x.t c ∧
    Continuous H ∧ ConvexOn ℝ (Icc 0 q) H ∧ MonotoneOn H unit ∧
    (∀ u ∈ unit, 0 ≤ H u) ∧ (∀ u, 0 < u → u ≤ q → fee B u ≤ H u) ∧
    x.mass * betaTail (x.u-1) x.m q ≤ x.floor ∧
    c + Margin.price (x.u-1) (x.m-2) q x.mass H ≤ x.amount

variable {k m : ℕ} {x : Box}

theorem Box.sound (C : Calibration k m) (h : InBox (k+1) (m+2) x)
    (ok : x.test = true) (e : x.witness) :
    cost (m+2) C.t ≤ x.amount := by
  obtain ⟨a,q,c,B,H,D,P,root,hc,hv,hu,hn,hg,tail,amt⟩ := e
  have l := h.2.1
  have b := h.2.2.1
  have p := (positive ok).2
  have cap : x.mass * betaTail (x.u-1) (x.m-2+2) q < deficit C.t := by
    rw [Nat.sub_add_cancel (by omega : 2 ≤ x.m)]
    exact tail.trans_lt (loss C h ok)
  exact (priced_program C (by omega : k ≤ x.u-1) (by omega : x.m-2 ≤ m)
    h.2.2.2 (rate C h ok) cap hc hv hu hn hg P root).trans amt

theorem Box.gap (h : InBox (k+1) (m+2) x) (ok : x.test = true) (e : x.witness) :
    Strict (k+1) (k+m+2) := by
  obtain ⟨C⟩ := calibration k m
  have a := (bounds h ok).1
  push_cast at a
  obtain ⟨l,t⟩ := positive ok
  have hk : 4 ≤ k+1 := by have := h.1;omega
  have hm : 4 ≤ m+2 := by have := h.2.2.1;omega
  by_contra b
  exact (not_le.mpr (excess hk hm a b C)) (sound C h ok e)

end
end Prophet58.Margin
