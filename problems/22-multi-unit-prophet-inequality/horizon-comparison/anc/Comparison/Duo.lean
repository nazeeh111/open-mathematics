import Comparison.Angle
import Comparison.Tile

/-! Test the same interval of tangent positions at two corners. A point
on the pass side is transported with ordinary interpolation. Only the
position on the other side uses selection-budget weights. -/
namespace Prophet58.Support
open Channel Set

structure Duo where
  c : ℕ
  n : ℕ
  r₀ : Shift
  l₀ : Shift
  r₁ : Shift
  l₁ : Shift
  low : ℕ
  g : ℕ

namespace Duo

def first (q : Duo) : TestBlock := ⟨q.c,q.n,q.r₀,q.l₀⟩
def last (q : Duo) : TestBlock := ⟨q.c,q.n,q.r₁,q.l₁⟩

def shiftRight (c g u : ℕ) (s : Shift) : Bool :=
  decide (u*g + (c*S+s.r)*S ≤ s.l*S*S)
def shiftLeft (c g u : ℕ) (s : Shift) : Bool :=
  decide (u*g + s.l*S*S ≤ (c*S+s.r)*S)
def checkFloor (a : Angle) (b low : ℕ) (s : Shift) : Bool :=
  a.testUnits b s.l s.r low a.minStep && a.testUnits b s.l s.r low a.maxStep

def clips (q : Duo) (a : Angle) (b : ℕ) : Bool :=
  jumpOK a.L q.low q.g &&
  (decide (S ≤ q.g) ||
    (checkFloor a b q.low q.r₀ && checkFloor a b q.low q.r₁)) &&
  shiftRight q.c q.g a.u₀ q.r₀ && shiftLeft q.c q.g a.v₀ q.l₀ &&
  shiftRight q.c q.g a.u₁ q.r₁ && shiftLeft q.c q.g a.v₁ q.l₁

def valid (q : Duo) (a : Angle) (b U V : ℕ) : Bool :=
  q.clips a b &&
  q.first.valid a.low a.band U V a.band.low a.B &&
  q.last.valid a.high a.band U V a.band.high a.B

noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

def start (q : Duo) (a : Angle) (t : ℝ) :=
  blend t (a.left q.r₀.l q.r₀.r) (a.left q.r₁.l q.r₁.r)

variable {q : Duo} {a : Angle} {t x w : ℝ} {c g u k m b U V : ℕ} {s : Shift}

theorem right (h : shiftRight c g u s = true) : u/(S:ℝ)*(g/(S:ℝ)) ≤ -s.val c := by
  have e := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true h)
  simp only [Nat.cast_add,Nat.cast_mul] at e
  have sp := S_pos
  apply le_of_mul_le_mul_right _ (mul_pos sp sp)
  unfold Shift.val
  rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_pos sp sp).ne',neg_mul,add_mul,
    ← mul_assoc (s.r/(S:ℝ)),div_mul_cancel₀ _ sp.ne']
  linarith only [e]

theorem left (h : shiftLeft c g u s = true) : u/(S:ℝ)*(g/(S:ℝ)) ≤ s.val c := by
  have e := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true h)
  simp only [Nat.cast_add,Nat.cast_mul] at e
  have sp := S_pos
  apply le_of_mul_le_mul_right _ (mul_pos sp sp)
  unfold Shift.val
  rw [div_mul_div_comm,div_mul_cancel₀ _ (mul_pos sp sp).ne',add_mul,
    ← mul_assoc (s.r/(S:ℝ)),div_mul_cancel₀ _ sp.ne']
  linarith only [e]

theorem position {i : ℕ} {s : ℝ} (d : x-q.start a t=i+s) :
    x = ((q.first.idx a.band i:ℝ)+s)+blend t q.first.arm q.last.arm := by
  unfold start blend Angle.left at d
  simp only [TestBlock.idx,TestBlock.arm,first,last,Shift.val,blend,Int.cast_add,
    Int.cast_sub,Int.cast_natCast]
  linarith only [d]

theorem price (f : Angle.Chosen a k t) (hu : a.band.shape U = true) (hv : a.band.shape V = true)
    (ok : q.valid a b U V = true) (n : 0 < q.n)
    (xl : q.start a t ≤ x) (xh : x ≤ q.start a t+q.n)
    (ml : a.B ≤ m+2) (mu : m+2 ≤ a.L+1) (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2)
    (atx : x=a.center+a.stride k t*(feedback m w-b)) :
    ∃ z, a.stride k t*(1+feedback m w-w) ≤ z ∧
      Test k (m+2) (a.amount t) a.low.deg
      (heightAt (a.band.profile U)) (heightAt (a.band.profile V)) x z := by
  have reg := f.data
  obtain ⟨i,hi,r,hr,eq⟩ := Tile.locate n (sub_nonneg.mpr xl)
    (show x-q.start a t ≤ q.n by linarith only [xh])
  simp only [valid,Bool.and_eq_true] at ok
  obtain ⟨⟨cl,low⟩,high⟩ := ok
  simp only [clips,checkFloor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cl
  obtain ⟨⟨⟨⟨⟨jg,base⟩,u₀⟩,v₀⟩,u₁⟩,v₁⟩ := cl
  have phase : S ≤ q.g ∨ q.low/(S:ℝ) ≤ feedback m w := by
    rcases base with e|⟨⟨a0,a1⟩,⟨b0,b1⟩⟩
    · exact Or.inl e
    have s : a.left q.r₀.l q.r₀.r ≤ x ∨ a.left q.r₁.l q.r₁.r ≤ x := by
      unfold start at xl
      by_contra! g
      have h := min_le_iff.mp (show min (a.left q.r₀.l q.r₀.r) (a.left q.r₁.l q.r₁.r) ≤ x from
        (blend_const t _).symm.le.trans ((blend_mono f.lo f.hi (min_le_left _ _) (min_le_right _ _)).trans xl))
      exact h.elim (not_le.mpr g.1) (not_le.mpr g.2)
    exact Or.inr (s.elim (fun l => Angle.locate f a0 a1 (l.trans_eq atx))
      (fun l => Angle.locate f b0 b1 (l.trans_eq atx)))
  have step := mul_le_mul_of_nonneg_left (jump_bound jg mu wl wh phase) f.bounds.1.le
  have d := TestBlock.side_by_side hu hv reg.grid reg.forLow low (i:=i) hi hr
  have e := TestBlock.side_by_side hu hv reg.grid reg.forHigh high (i:=i) hi hr
  try dsimp only at d e
  rw [← reg.matchDeg] at e
  obtain ⟨lb,ub⟩ := shifts f.cap (Nat.cast_nonneg _) (Nat.cast_nonneg _) f.lo f.hi f.eq
    (right u₀) (right u₁) (left v₀) (left v₁)
  have bp : 0 < (a.B:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) reg.size)
  have ml' : (a.B:ℝ) ≤ m+2 := by exact_mod_cast ml
  obtain ⟨z,sz,fz⟩ := joint_step (spline (Band.convex hu)) (spline (Band.convex hv))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) f.cap bp ml' f.lo f.hi f.eq
    lb ub (position eq) (show a.stride k t=_ from rfl)
    ((Band.convex hv).support _) d e
  exact ⟨z,step.trans sz,fz⟩

end
end Duo
end Prophet58.Support

