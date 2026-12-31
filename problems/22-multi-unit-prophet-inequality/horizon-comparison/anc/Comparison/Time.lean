import Comparison.Fringe

/-! Use one validated quadratic segment of a price comparison.
The endpoints of two consecutive segments must be the same profile. -/
namespace Prophet58.Support
open Set Channel Curve Curve.Level Products

structure Segment where
  r : ℕ
  middle : ℕ
  last : ℕ
  lane : Lane

namespace Segment
def span (s : Segment) (k m u : ℕ) : Span :=
  ⟨k+1,m+2,s.r,u,s.middle,s.last⟩

def valid (s : Segment) (k m H n u : ℕ) (a : Angle) : Bool :=
  let z := s.span k m u
  z.shapes a.band && z.sides a.band && s.lane.valid a H m n z

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6100

def transition (k m H : ℕ) (a : Angle) (n : ℕ) (X Y : Level) :=
  ∀ w : ℝ, 0 ≤ w → w ≤ (m:ℝ)+2 → ∃ d,
    H/(S:ℝ)*(1+feedback m w-w) ≤ d ∧
    Test (k+1) (m+2) (a.low.amount a.band) a.low.deg X.height Y.height
      (a.center + H/(S:ℝ)*(feedback m w-n)) d

variable {k m H i u n : ℕ} {s : Segment} {a : Angle}

structure Grid (a : Angle) (H : ℕ) : Prop where
  scale : 0 < H/(S:ℝ)
  tail : H/(S:ℝ) ≤ a.tail
  tariff : a.low.valid = true
  space : 0 < a.band.R
  radius : 0 < a.band.J

theorem step (g : Grid a H) (v : s.valid k m H n u a = true) (hi : i ≤ s.r) :
    let z := s.span k m u
    transition k m H a (n+i) (z.value a.band i) (z.value a.band (i+1)) := by
  intro z w wl wh
  simp only [valid,Bool.and_eq_true] at v
  obtain ⟨⟨sh,y⟩,p⟩ := v
  let x := a.center+H/(S:ℝ)*(feedback m w-((n+i:ℕ):ℝ))
  have k0 : (z.K:ℝ)=(k:ℝ)+1 := by simp [z,span]
  have m0 : (z.M:ℝ)=(m:ℝ)+2 := by simp [z,span]
  change ∃ d, _ ∧ Test ((k:ℝ)+1) ((m:ℝ)+2) _ _ _ _ x d
  rw [← k0,← m0]
  by_cases out : x ≤ 0 ∨ (a.finish:ℝ) ≤ x
  · have l := Pair.jump wl wh
    have h := jump_bound (L:=m+1) (g:=S) (b0:=0) (by simp [jumpOK]) le_rfl wl wh (Or.inl le_rfl)
    rw [div_self S_pos.ne'] at h
    exact ⟨_,le_rfl,Span.tail sh y out (mul_nonneg g.scale.le l)
      ((mul_le_of_le_one_right g.scale.le h).trans g.tail) hi⟩
  push_neg at out
  obtain ⟨t,ht,e,c,d⟩ := Span.clock (z:=z) hi
  have eq : x=a.center+H/(S:ℝ)*(feedback m w-((n:ℝ)+z.r*t)) := by
    unfold x
    rw [Nat.cast_add,e]
  rw [Span.value,Span.value,Nat.cast_add,Nat.cast_one,c,d]
  exact Lane.inside p sh g.tariff g.space g.scale ht wl wh eq out.1 out.2

def safe (X : Level) := X.Good ∧ ∀ t : ℝ, 0 ≤ X.height t

theorem shape (v : s.valid k m H n u a = true) (hi : i ≤ s.r+1) :
    safe ((s.span k m u).value a.band i) := by
  simp only [valid,Bool.and_eq_true] at v
  have h := Span.mem_time (z:=s.span k m u) hi
  exact ⟨Span.direction v.1.1 h,Span.nonnegative v.1.1 h⟩

end
end Segment
end Prophet58.Support
