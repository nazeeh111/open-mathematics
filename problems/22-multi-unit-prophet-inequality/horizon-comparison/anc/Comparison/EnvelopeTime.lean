import Comparison.Row
import Comparison.InvoiceTime
import Comparison.Cost

/-! A bound on all prices along one quadratic time interval, including
the two infinite spatial extensions. -/
namespace Prophet58.Support.Delay
open Channel Curve.Level
noncomputable section
open Set
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

variable {k u j : ℕ} {K μ x L R r l s t : ℝ} {q : Panel}
  {b : Band} {z : SliceData} {a : Angle} {A B C : Curve.Level}

theorem identify (K μ x L R r : ℝ) (A B C : Curve.Level) :
    Curve.along r (FrameAt K μ x L A) (FrameAt K μ x ((L+R)/2) B) (FrameAt K μ x R C) =
      FrameAt K μ x (Curve.avg r L R) (path r A B C) := by
  simp only [FrameAt,Curve.along,Curve.quad,Curve.avg,path,affine]
  congr 1 <;> (try funext q) <;> ring

theorem no_height : Supported (fun _ : ℝ => (0:ℝ)) := by
  intro q
  exact ⟨0,by simp⟩

theorem reduce (kp : 0 ≤ K) (a : A.Good) (b : B.Good) (c : C.Good)
    (h : Curve.Four (FrameAt K μ x L A) (FrameAt K μ x ((L+R)/2) B)
      (FrameAt K μ x R C) x 0 s 0 t j)
    (hr : r ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l) :
    remCost K (path r A B C) x (Curve.avg r s t) l ≤
      Curve.avg r L R + μ*l^(j+1) := by
  have y := Curve.bound (f:=FrameAt K μ x L A)
    (g:=FrameAt K μ x ((L+R)/2) B) (h:=FrameAt K μ x R C)
    no_height no_height no_height (Curve.Panel.multiple kp a.support)
      (Curve.Panel.multiple kp b.support) (Curve.Panel.multiple kp c.support) hr.1 hr.2 h hl
  rw [identify,show Curve.avg r 0 0 = 0 by simp [Curve.avg],residual] at y
  exact sub_le_iff_le_add'.mp y

def SliceData.along (z : SliceData) (b : Band) (u : ℕ) (t : ℝ) :=
  path t (Products.level b u) (Products.level b z.mid) (Products.level b z.last)

def SliceData.pay (z : SliceData) (a : Angle) (r x : ℝ) :=
  (a.B:ℝ) * Curve.avg r (z.low.value a.band x) (z.high.value a.band x)

def Panel.amount (q : Panel) (b : Band) (t : ℝ) :=
  Curve.avg t (q.fromPos.val b.offset) (q.toPos.val b.offset)

theorem Panel.local_bound (ok : q.test a k u z = true) (sh : z.shapes a.band u = true)
    (p : a.low.valid = true) (w : 0 < a.band.R)
    (hr : r ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l) (hx : 0 < x) (hq : x ≤ q.cells) :
    remCost k (z.along a.band u r) x (q.amount a.band r) l ≤
      z.pay a r x + a.low.amount a.band*l^(a.low.deg+1) := by
  have v := ok
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨i,hi,t,ht,e⟩ := Tile.locate v.1.1.1.1.1.1.1 hx.le hq
  have f := q.four ok sh p w hi ht
  simp only [SliceData.shapes,Bool.and_eq_true] at sh
  have y := reduce (Nat.cast_nonneg k) (Track.direction sh.1.1.1.1)
    (Track.direction sh.1.1.1.2) (Track.direction sh.1.1.2) f hr hl
  rw [show Ordinates.position a.band a.band.offset i t=x by
    simp only [Ordinates.position,add_sub_cancel_right,Int.cast_natCast,e]] at y
  refine y.trans_eq ?_
  unfold SliceData.pay
  rw [show ∀ A B : ℝ, Curve.avg r ((a.B:ℝ)*A) (a.B*B) = a.B*Curve.avg r A B by
    intro A B;unfold Curve.avg; ring]

theorem SliceData.safe (h : z.shapes b u = true) (hr : r ∈ Icc (0:ℝ) 1) :
    (z.along b u r).Good ∧ ∀ y, 0 ≤ (z.along b u r).height y := by
  simp only [shapes,Bool.and_eq_true] at h
  refine ⟨(Track.direction h.1.1.1.1).path (Track.direction h.1.1.1.2)
    (Track.direction h.1.1.2) hr,fun y => ?_⟩
  have a₀ := Band.pos_height h.1.1.1.1 y
  have a₁ := Band.pos_height h.1.1.1.2 y
  have a₂ := Band.pos_height h.1.1.2 y
  have l := hr.1
  have v := sub_nonneg.mpr hr.2
  simp only [SliceData.along,path,affine,Curve.avg,Products.level]
  positivity

end
end Prophet58.Support.Delay
