import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quadratic cardinal spline, with a specified supporting line
at every abscissa. Space is measured in cells in this file. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 800000

def quad (a b c t : ℝ) := (1-t)^2*a + 2*t*(1-t)*b + t^2*c

theorem quad_mono {a b c d e f t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h₁ : a ≤ d) (h₂ : b ≤ e) (h₃ : c ≤ f) :
    quad a b c t ≤ quad d e f t := by
  have hx := ht.1
  have hy := sub_nonneg.mpr ht.2
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))

theorem quad_constant (a t : ℝ) : quad a a a t = a := by unfold quad;ring

abbrev Profile := ℤ → ℝ
def inc (v : Profile) (i : ℤ) := v i - v (i-1)
def Bent (v : Profile) : Prop := ∀ i, inc v i ≤ inc v (i+1)

def piece (v : Profile) (i : ℤ) (t : ℝ) :=
  quad ((v (i-1)+v i)/2) (v i) ((v i+v (i+1))/2) t
def grad (v : Profile) (i : ℤ) (t : ℝ) :=
  (1-t)*inc v i + t*inc v (i+1)
def heightAt (v : Profile) (x : ℝ) := piece v ⌊x⌋ (x-⌊x⌋)
def slopeAt (v : Profile) (x : ℝ) := grad v ⌊x⌋ (x-⌊x⌋)

variable {v : Profile} {i j : ℤ} {s t : ℝ}

theorem located (x : ℝ) : ∃ (i : ℤ) (t : ℝ),
    t ∈ Icc (0:ℝ) 1 ∧ x = i+t := by
  refine ⟨⌊x⌋,x-⌊x⌋,⟨sub_nonneg.mpr (Int.floor_le x),?_⟩,by ring⟩
  linarith only [Int.lt_floor_add_one x]

theorem on_cell (v : Profile) (i : ℤ) (ht : t ∈ Icc (0:ℝ) 1) :
    heightAt v (i+t) = piece v i t ∧ slopeAt v (i+t) = grad v i t := by
  unfold heightAt slopeAt
  rcases ht.2.eq_or_lt with r|r
  · subst t
    rw [show (i:ℝ)+1=((i+1:ℤ):ℝ) by push_cast; rfl,Int.floor_intCast,sub_self]
    simp [piece,quad,grad]
  · have e : ⌊(i:ℝ)+t⌋ = i :=
      Int.floor_eq_iff.mpr ⟨le_add_of_nonneg_right ht.1, add_lt_add_left r _⟩
    rw [e,show (i:ℝ)+t-i=t by ring]
    exact ⟨rfl,rfl⟩

theorem inc_succ (v : Profile) (i : ℤ) : inc v (i+1) = v (i+1)-v i := by
  simp [inc]

theorem Bent.lower (h : Bent v) (i j : ℤ) {p : ℝ}
    (hp : inc v i ≤ p) (hu : p ≤ inc v (i+1)) :
    v i + p*((j:ℝ)-i) ≤ v j := by
  have mo : Monotone (inc v) := monotone_int_of_le_succ h
  rcases le_total i j with a|a
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j=i+n := ⟨(j-i).toNat,by omega⟩
    clear a
    induction n with
    | zero => simp
    | succ n ih =>
      have b := hu.trans (mo (show i+1 ≤ i+n+1 by omega))
      rw [inc_succ] at b
      rw [show (i:ℤ)+↑(n+1)=i+n+1 by omega]
      push_cast at ih ⊢
      linarith only [ih,b]
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j=i-n := ⟨(i-j).toNat,by omega⟩
    clear a
    induction n with
    | zero => simp
    | succ n ih =>
      have b := (mo (show i-(n:ℤ) ≤ i by omega)).trans hp
      rw [inc] at b
      rw [show (i:ℤ)-↑(n+1)=i-n-1 by omega]
      push_cast at ih ⊢
      linarith only [ih,b]

theorem affine_lower (v : Profile) (a p : ℝ)
    (h : ∀ j : ℤ, a+p*(j:ℝ) ≤ v j) (x : ℝ) :
    a+p*(x-1/2) ≤ heightAt v x := by
  obtain ⟨i,t,ht,rfl⟩ := located x
  rw [(on_cell v i ht).1]
  have l := h (i-1)
  have c := h i
  have r := h (i+1)
  push_cast at l r
  refine le_trans (le_of_eq ?_) (quad_mono ht
    (show a+p*((i:ℝ)-1/2) ≤ (v (i-1)+v i)/2 by linarith only [l,c]) c
    (show a+p*((i:ℝ)+1/2) ≤ (v i+v (i+1))/2 by linarith only [c,r]))
  unfold quad
  ring

theorem Bent.line (h : Bent v) (i : ℤ) {p : ℝ}
    (hp : inc v i ≤ p) (hu : p ≤ inc v (i+1)) (x : ℝ) :
    v i + p*(x-i-1/2) ≤ heightAt v x := by
  refine le_trans (le_of_eq ?_) (affine_lower v (v i - p*i) p ?_ x)
  · ring
  · intro j
    linarith only [h.lower i j hp hu]

theorem express (v : Profile) (i : ℤ) (t : ℝ) :
    piece v i t = v i + (t-1/2)*inc v i + t^2/2*(inc v (i+1)-inc v i) := by
  rw [piece,quad,inc_succ,inc]
  ring

theorem Bent.support (h : Bent v) (x y : ℝ) :
    heightAt v x + (y-x)*slopeAt v x ≤ heightAt v y := by
  obtain ⟨i,t,ht,rfl⟩ := located x
  rw [(on_cell v i ht).1,(on_cell v i ht).2,express,grad]
  have p := sub_nonneg.mpr (h i)
  rcases le_total y (i:ℝ) with l|l
  · apply le_trans _ (h.line i le_rfl (h i) y)
    have a : 0 ≤ t*(i-y+t/2) := mul_nonneg ht.1
      (add_nonneg (sub_nonneg.mpr l) (div_nonneg ht.1 (by norm_num)))
    linarith only [mul_nonneg a p]
  rcases le_total ((i:ℝ)+1) y with u|u
  · apply le_trans _ (h.line i (h i) le_rfl y)
    have a : 0 ≤ (1-t)*(y-i-(1+t)/2) :=
      mul_nonneg (sub_nonneg.mpr ht.2) (by linarith only [u,ht.2])
    linarith only [mul_nonneg a p]
  have a : y-(i:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr l,by linarith only [u]⟩
  have e := (on_cell v i a).1
  rw [show (i:ℝ)+(y-i)=y by ring,express] at e
  rw [e]
  linarith only [mul_nonneg (sq_nonneg (y-i-t)) p]

end
end Prophet58.Channel
