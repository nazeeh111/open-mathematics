import Comparison.Block
import Comparison.Geometry

/-! One tile covers an entire interval of possible positions at the
pass child. The interval is measured in spatial cells. Both corner
tests use the same tangent point and the same pass coordinate. -/
namespace Prophet58.Support
open Channel Set

structure Tile where
  block : TestBlock
  alt : Shift
  low : ℕ
  g : ℕ

namespace Tile

def other (a : Tile) : TestBlock := { a.block with left := a.alt }

def shifts (a : Tile) (r : Region) (b : ℕ) : Bool :=
  let c := a.block.right.l
  let f := a.block.right.r
  jumpOK r.L a.low a.g &&
  (decide (S ≤ a.g) ||
    (r.floorTest b c f a.low r.band.low && r.floorTest b c f a.low r.band.high)) &&
  r.shiftTest c f a.block.left.l a.block.left.r a.g r.band.low &&
  r.shiftTest c f a.alt.l a.alt.r a.g r.band.high

def valid (a : Tile) (r : Region) (p : Tariffs) (b u v : ℕ) :=
  a.shifts r b &&
  a.block.valid p r.band u v r.band.low r.B &&
  a.other.valid p r.band u v r.band.high r.B

noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
def start (a : Tile) (r : Region) := r.left a.block.right.l a.block.right.r

variable {r : Region} {a : Tile} {p : Tariffs} {k m b u v : ℕ} {w x : ℝ}

theorem locate {n : ℕ} (h : 0 < n) (hx : 0 ≤ x) (hn : x ≤ n) :
    ∃ i : ℕ, i < n ∧ ∃ t ∈ Icc (0:ℝ) 1, x = i+t := by
  rcases hn.eq_or_lt with e|e
  · refine ⟨n-1,by omega,1,⟨zero_le_one,le_rfl⟩,?_⟩
    rw [Nat.cast_sub h,Nat.cast_one,sub_add_cancel,e]
  let i := ⌊x⌋₊
  have y : (i:ℝ) ≤ x := Nat.floor_le hx
  have z : x < (i:ℝ)+1 := Nat.lt_floor_add_one x
  exact ⟨i,by exact_mod_cast y.trans_lt e,x-i,
    ⟨sub_nonneg.mpr y,by linarith only [z]⟩,by ring⟩

theorem both (hu : r.band.shape u = true) (hv : r.band.shape v = true)
    (p₀ : p.valid = true) (reg : r.ready = true)
    (ok : a.valid r p b u v = true) (hn : 0 < a.block.n)
    (xl : a.start r ≤ x) (xh : x ≤ a.start r + a.block.n)
    (kl : r.band.low ≤ k) (ku : k ≤ r.band.high)
    (ml : r.B ≤ m+2) (mu : m+2 ≤ r.L+1)
    (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2)
    (atx : x = r.center + r.stride k * (feedback m w - b)) :
    ∃ z, r.stride k * (1+feedback m w-w) ≤ z ∧
      Test k (m+2) (p.amount r.band) p.deg
        (heightAt (r.band.profile u)) (heightAt (r.band.profile v)) x z := by
  obtain ⟨l,h,B,_,_,R,_⟩ := Region.specifications reg
  have lk : 0 < r.band.low := by omega
  have kp := lk.trans_le kl
  have hk := kp.trans_le ku
  have bp : (0:ℝ) < r.B := Nat.cast_pos.mpr (by omega)
  have ml' : (r.B:ℝ) ≤ m+2 := by exact_mod_cast ml
  obtain ⟨i,hi,t,ht,eq⟩ := locate hn (sub_nonneg.mpr xl)
    (show x-a.start r ≤ a.block.n by linarith only [xh])
  simp only [valid,Bool.and_eq_true] at ok
  obtain ⟨⟨g,first⟩,last⟩ := ok
  simp only [shifts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨jg,floor⟩,e₁⟩,e₂⟩ := g
  have pass : S ≤ a.g ∨ a.low/(S:ℝ) ≤ feedback m w := by
    rcases floor with z|⟨lo,up⟩
    · exact Or.inl z
    exact Or.inr (Region.inside reg kl ku lo up (xl.trans_eq atx))
  have jump := jump_bound jg mu wl wh pass
  have pstep := mul_le_mul_of_nonneg_left jump (r.stride_pos reg kp).le
  let q := (a.block.idx r.band i:ℝ)+t
  let D := slopeAt (r.band.profile v) q
  let A := heightAt (r.band.profile v) q + (x-q)*D
  have xp : q - a.block.right.val a.block.c = x := by
    unfold q TestBlock.idx Shift.val
    unfold start Region.left at eq
    push_cast
    linarith only [eq]
  have st (y : Shift) :
      y.val a.block.c - a.block.right.val a.block.c =
        Region.step a.block.right.l a.block.right.r y.l y.r := by
    unfold Shift.val Region.step
    ring
  have a₁ := TestBlock.atPoint hu hv R p₀ first hi ht
  have a₂ := TestBlock.atPoint hu hv R p₀ last hi ht
  dsimp only [other] at a₁ a₂
  change At _ _ _ _ _ _ (q-a.block.right.val a.block.c) _
    (heightAt (r.band.profile v) q + (q-a.block.right.val a.block.c-q)*D) D at a₁ a₂
  rw [xp,st] at a₁ a₂
  have left : (r.band.low:ℝ) ≤ k := by exact_mod_cast kl
  have right : (k:ℝ) ≤ r.band.high := by exact_mod_cast ku
  obtain ⟨s,sl,su,ks⟩ := fraction left right
  have line (y : ℝ) : A + (y-x)*D ≤ heightAt (r.band.profile v) y := by
    unfold A D
    linarith only [(Band.convex hv).support q y]
  obtain ⟨z,lz,bz⟩ := interval (spline (Band.convex hv)) (Nat.cast_pos.mpr lk)
    left right bp ml' sl su ks (r.mix_stride reg kp ks)
    (r.shift_sound reg lk e₁) (r.shift_sound reg hk e₂) line a₁ a₂
  exact ⟨z,pstep.trans lz,bz⟩

end
end Tile
end Prophet58.Support

