import Comparison.Cost
import Comparison.Endpoint
import Comparison.Arc

/-! A lane covers all spatial positions in the finite part of a
comparison. It suffices to cover the two extreme times in a block.
The tangent point can move as time varies. -/
namespace Prophet58.Support
open Set Channel Curve Curve.Level

structure Lane where
  c : ℕ
  n : ℕ
  lo : Edge
  hi : Edge

namespace Lane

def track (p : Lane) : Track := ⟨p.c,p.n,p.lo.right,p.lo.left,p.hi.right,p.hi.left⟩

def ends (p : Lane) (a : Angle) : Bool :=
  let start : Arc.Ends := ⟨p.lo.right,p.hi.right⟩
  let finish : Arc.Ends := ⟨Arc.plus p.lo.right p.n,Arc.plus p.hi.right p.n⟩
  Arc.joined start (Arc.beginAt a) && Arc.joined (Arc.finish a) finish && decide (0 < p.n)

def valid (p : Lane) (a : Angle) (h m n : ℕ) (z : Span) : Bool :=
  p.ends a && Edge.valid p.lo p.hi a h m n z.r && p.track.paid z a.band a.low

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6900

variable {p : Lane} {a : Angle} {z : Span} {i n m h : ℕ} {w t x : ℝ}

def beginAt (p : Lane) (a : Angle) (t : ℝ) :=
  blend t (p.lo.atStart a) (p.hi.atStart a)

theorem covers (e : p.ends a = true) (ht : t ∈ Icc (0:ℝ) 1) :
    p.beginAt a t ≤ 0 ∧ (a.finish:ℝ) ≤ p.beginAt a t+p.n ∧ 0 < p.n := by
  simp only [ends,Bool.and_eq_true,decide_eq_true_eq] at e
  have l := Arc.joined_sound (a:=a) ht.1 ht.2 e.1.1
  have u := Arc.joined_sound (a:=a) ht.1 ht.2 e.1.2
  simp only [Arc.beginAt,Arc.finish,Arc.atPos,Arc.plus,Angle.left,blend,
    Nat.cast_add,Nat.cast_zero,zero_div,sub_self,sub_zero,zero_mul,mul_zero,add_zero] at l u
  unfold beginAt Edge.atStart Angle.left blend
  exact ⟨by linarith only [l],by linarith only [u],e.2⟩

theorem location (e : p.ends a = true) (ht : t ∈ Icc (0:ℝ) 1)
    (l : 0 < x) (u : x < a.finish) :
    ∃ i < p.track.n, ∃ r ∈ Icc (0:ℝ) 1,
      Ordinates.position a.band p.track.c i r+p.track.right t=x := by
  obtain ⟨v,s,n⟩ := covers e ht
  obtain ⟨i,j,r,b,d⟩ := Tile.locate n (sub_nonneg.mpr (v.trans l.le))
    (show x-p.beginAt a t ≤ p.n by linarith only [s,u])
  refine ⟨i,j,r,b,?_⟩
  simp only [Ordinates.position,Track.right,track,avg,Shift.val,beginAt,Edge.atStart,
    Angle.left,blend,Int.cast_sub,Int.cast_add,Int.cast_natCast] at d ⊢
  linarith only [d]

theorem inside (r : p.valid a h m n z = true) (b : z.shapes a.band = true)
    (v : a.low.valid = true) (g : 0 < a.band.R) (hp : 0 < (h:ℝ)/S)
    (ht : t ∈ Icc (0:ℝ) 1) (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2)
    (eq : x=a.center + h/(S:ℝ)*(feedback m w-((n:ℝ)+z.r*t)))
    (l : 0 < x) (u : x < a.finish) :
    ∃ d, h/(S:ℝ)*(1+feedback m w-w) ≤ d ∧
      Test z.K z.M (a.low.amount a.band) a.low.deg
        (path ((1-z.step)*t) (z.A a.band) (z.B a.band) (z.C a.band)).height
        (path (z.step+(1-z.step)*t) (z.A a.band) (z.B a.band) (z.C a.band)).height x d := by
  simp only [valid,Bool.and_eq_true] at r
  obtain ⟨⟨e,d⟩,ok⟩ := r
  obtain ⟨i,hi,j,hj,f⟩ := location e ht l u
  have ac := Track.test b v g ok hi hj ht
  rw [f] at ac
  have base := (covers e ht).1.trans l.le
  have a0 := Edge.estimate p.c d hp ht.1 ht.2 wl wh (base.trans_eq eq)
  refine ⟨_,a0.trans_eq ?_,ac⟩
  simp only [Edge.length,Track.right,Track.left,track,avg,blend]
  ring

end
end Lane
end Prophet58.Support
