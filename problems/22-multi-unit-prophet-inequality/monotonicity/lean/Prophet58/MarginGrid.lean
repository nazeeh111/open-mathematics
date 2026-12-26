import Prophet58.MarginAdjacent
import Prophet58.MarginSamples
import Prophet58.MarginBoxTest

/-! Reduction of the rectangular computation to scalar comparisons.
The certificates are finite samples, breakpoints and hinge weights.
There is no quantifier over decisions in an interval or affine lines. -/
namespace Prophet58.Margin
noncomputable section
open Set Affine

namespace Menu

variable (a : Menu) {L : ℕ} {D E : Column} {x c u p G : ℝ}

def pointTest (D E : Column) (x c G u p : ℝ) : Prop :=
  ∃ v w, (1-u)*G ≤ v ∧ p*G ≤ w ∧ D.chord E x c v w (a.B p)

theorem point_ok (h : a.pointTest D E x c G u p) :
    a.atKnot D.data E.data x c G u p := by
  obtain ⟨v,w,hv,hw,z⟩ := h
  exact ⟨v,w,hv,hw,Column.chord_sound z⟩

def checkNode (L : ℕ) (D E : Column) (x c : ℝ) : Prop :=
  ∃ G, 0 ≤ G ∧ Jump L a.left x G ∧ ∀ u v, a.Neighbours u v →
    a.pointTest D E x c G u u ∧ a.pointTest D E x c G u v

theorem node_ok (h : a.checkNode L D E x c) :
    a.Node L D.data E.data x c := by
  obtain ⟨g,hg,j,points⟩ := h
  refine ⟨g,hg,jump_sound hg j,fun u v h => ?_⟩
  exact ⟨a.point_ok (points u v h).1,a.point_ok (points u v h).2⟩

def check (L : ℕ) (D : ℕ → Column) : Prop :=
  (∀ z ∈ (D 0).points, z.1 ≤ z.2) ∧
    ∀ b, b < L → (D (b+1)).previous (D b) ∧
      ∀ z ∈ (D (b+1)).points, 0 < z.1 → a.checkNode L (D (b+1)) (D b) z.1 z.2

theorem program {d : ℕ → Column} (h : a.check L d) :
    Program L (fun b => (d b).data) a.left a.right a.B := by
  refine ⟨a.pos,a.order,a.last,a.B_zero,fun p _ _ => a.B_nn p,
    fun {x c} v => h.1 (x,c) v,fun b hb => Column.base (h.2 b hb).1,?_⟩
  intro b hb p hl hr
  have t := h.2 b hb
  exact a.permit (Column.base t.1) (fun {x c} hx hpos =>
    a.node_ok (t.2 (x,c) hx hpos)) hl hr

def due (i n : ℕ) (R : ℝ) :=
  R * (((i:ℝ)+n+3)/((n:ℝ)+2) * a.curve.total i (n+1))

end Menu

def Box.grid (x : Box) : Prop :=
  ∃ (a : Menu) (d : ℕ → Column) (c : ℝ), a.check x.t d ∧
    ((x.t:ℝ),c) ∈ (d x.t).points ∧
    x.mass * polynomial (x.u-1) a.right x.m ≤ x.floor ∧
    c + a.due (x.u-1) (x.m-2) x.mass ≤ x.amount

theorem Box.grid_sound {x : Box} (h : x.grid) : x.witness := by
  obtain ⟨a,d,c,test,root,cap,amt⟩ := h
  refine ⟨a.left,a.right,c,a.B,a.curve.H,fun b => (d b).data,a.program test,root,
    a.curve.H_cont,a.curve.H_convex _,a.curve.H_mono.monotoneOn _,fun u _ => a.curve.H_nn u,
    fun u _ _ => a.pays u,?_,?_⟩
  · rwa [polynomial_eq] at cap
  · rw [Margin.price,a.curve.H_total]
    exact amt

theorem Box.grid_gap {k m : ℕ} {x : Box}
    (h : InBox (k+1) (m+2) x) (ok : x.test = true) (e : x.grid) :
    Strict (k+1) (k+m+2) :=
  Box.gap h ok (grid_sound e)

end
end Prophet58.Margin
