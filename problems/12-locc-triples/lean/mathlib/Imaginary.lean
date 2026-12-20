import Mathlib.Data.Real.Sqrt
import BranchTree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace LOCC.QuquartTree
open Matrix Complex
noncomputable section

abbrev Three := ℝ × ℝ × ℝ

def dot3 (x y : Three) : ℝ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def cross3 (x y : Three) : Three :=
  (x.2.1*y.2.2-x.2.2*y.2.1, x.2.2*y.1-x.1*y.2.2, x.1*y.2.1-x.2.1*y.1)
def scale3 (c : ℝ) (x : Three) : Three := (c*x.1,c*x.2.1,c*x.2.2)
def zero3 : Three := (0,0,0)
def skew₂ : QubitGate := !![0,1;-1,0]
def quat (M : QubitGate) : Prop := skew₂ * Mᴴᵀ = M * skew₂
def imaginary (v : Three) : QubitGate :=
  !![(v.1:ℂ)*I,(v.2.1:ℂ)+v.2.2*I; -(v.2.1:ℂ)+v.2.2*I,-(v.1:ℂ)*I]

theorem binary_cases : ∀ j : Binary, j = 0 ∨ j = 1 := by decide

theorem quat_entries {M : QubitGate} (h : quat M) :
    M 0 0 = star (M 1 1) ∧ M 1 0 = -star (M 0 1) := by
  have h₁ := congrArg (fun A : QubitGate => A 0 1) h
  have h₂ := congrArg (fun A : QubitGate => A 1 1) h
  simp [skew₂,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩

theorem quat_real_trace {M : QubitGate} (h : quat M) : (trace M).im = 0 := by
  rw [trace, Fin.sum_univ_two, diag_apply, diag_apply, (quat_entries h).1]
  simp

theorem imaginary_of_traceless {M : QubitGate} (h : quat M) (zero : trace M = 0) :
    ∃ v, M = imaginary v := by
  obtain ⟨diagonal,off⟩ := quat_entries h
  have z : M 0 0 + M 1 1 = 0 := by simpa [trace,Fin.sum_univ_two] using zero
  have other : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans z)
  have re_zero : (M 0 0).re = 0 := by
    rw [other] at diagonal
    have re := congrArg Complex.re diagonal
    simp only [star_neg,neg_re,Complex.star_def,conj_re] at re
    linarith only [re]
  refine ⟨((M 0 0).im,(M 0 1).re,(M 0 1).im),?_⟩
  apply Matrix.ext
  intro i j
  rcases binary_cases i with rfl | rfl <;> rcases binary_cases j with rfl | rfl <;>
    apply Complex.ext <;> simp [imaginary,other,re_zero,off]

theorem imaginary_star (v : Three) : (imaginary v)ᴴ = -imaginary v := by
  apply Matrix.ext
  intro i j
  rcases binary_cases i with rfl | rfl <;> rcases binary_cases j with rfl | rfl <;>
    apply Complex.ext <;> simp [imaginary]

theorem imaginary_trace (v : Three) : trace (imaginary v) = 0 := by
  simp [trace,Fin.sum_univ_two,imaginary]

theorem imaginary_anti (v w : Three) :
    imaginary v * imaginary w + imaginary w * imaginary v =
      (-2 * (dot3 v w : ℂ)) • (1 : QubitGate) := by
  apply Matrix.ext
  intro i j
  rcases binary_cases i with rfl | rfl <;> rcases binary_cases j with rfl | rfl <;>
    apply Complex.ext <;>
    simp [imaginary,dot3,Matrix.mul_apply,Fin.sum_univ_two,mul_re,mul_im] <;> ring

theorem imaginary_cycle (x y z : Three) :
    (trace (imaginary x * imaginary y * imaginary z)).re = -2 * dot3 (cross3 x y) z := by
  simp [trace,imaginary,dot3,cross3,Matrix.mul_apply,Fin.sum_univ_two,mul_re,mul_im]
  ring

theorem dot3_scale (a : ℝ) (x y : Three) : dot3 (scale3 a x) y = a * dot3 x y := by
  simp only [dot3,scale3]; ring

theorem cross3_orthogonal (x y : Three) :
    dot3 (cross3 x y) x = 0 ∧ dot3 (cross3 x y) y = 0 := by
  constructor <;> simp only [cross3,dot3] <;> ring

theorem cross3_cyclic (x y z : Three) :
    dot3 (cross3 x y) z = dot3 (cross3 y z) x := by
  simp only [cross3,dot3]; ring

private theorem parallel_normal (x y z : Three)
    (xy : cross3 x y = zero3) (zx : cross3 z x = zero3)
    (h : x.1 ≠ 0 ∨ x.2.1 ≠ 0) :
    ∃ v, v ≠ zero3 ∧ dot3 v x = 0 ∧ dot3 v y = 0 ∧ dot3 v z = 0 := by
  refine ⟨(-x.2.1,x.1,0),?_,?_,?_,?_⟩
  · intro he
    rcases h with h | h
    · exact h (congrArg (fun p : Three => p.2.1) he)
    · exact (neg_ne_zero.mpr h) (congrArg Prod.fst he)
  · simp only [dot3]; ring
  · have h₁ := congrArg (fun p : Three => p.2.2) xy
    simp only [dot3,zero3,cross3] at h₁ ⊢
    linarith only [h₁]
  · have h₂ := congrArg (fun p : Three => p.2.2) zx
    simp only [dot3,zero3,cross3] at h₂ ⊢
    linarith only [h₂]

theorem nonzero_normal (x y z : Three) (h : dot3 (cross3 x y) z = 0) :
    ∃ v, v ≠ zero3 ∧ dot3 v x = 0 ∧ dot3 v y = 0 ∧ dot3 v z = 0 := by
  by_cases xy : cross3 x y = zero3
  swap
  · exact ⟨_,xy,(cross3_orthogonal x y).1,(cross3_orthogonal x y).2,h⟩
  by_cases yz : cross3 y z = zero3
  swap
  · exact ⟨_,yz,(cross3_cyclic x y z).symm.trans h,(cross3_orthogonal y z).1,
      (cross3_orthogonal y z).2⟩
  by_cases zx : cross3 z x = zero3
  swap
  · exact ⟨_,zx,(cross3_orthogonal z x).2,(cross3_cyclic z x y).trans h,
      (cross3_orthogonal z x).1⟩
  by_cases hx : x.1 ≠ 0 ∨ x.2.1 ≠ 0
  · exact parallel_normal x y z xy zx hx
  by_cases hy : y.1 ≠ 0 ∨ y.2.1 ≠ 0
  · obtain ⟨v,hv,a,b,c⟩ := parallel_normal y z x yz xy hy
    exact ⟨v,hv,c,a,b⟩
  by_cases hz : z.1 ≠ 0 ∨ z.2.1 ≠ 0
  · obtain ⟨v,hv,a,b,c⟩ := parallel_normal z x y zx yz hz
    exact ⟨v,hv,b,c,a⟩
  push_neg at hx hy hz
  exact ⟨(1,0,0),by simp [zero3],by simp [dot3,hx.1],by simp [dot3,hy.1],
    by simp [dot3,hz.1]⟩

theorem unit_normal {x y z : Three} (h : dot3 (cross3 x y) z = 0) :
    ∃ v, dot3 v v = 1 ∧ dot3 v x = 0 ∧ dot3 v y = 0 ∧ dot3 v z = 0 := by
  obtain ⟨u,hnx,hx,hy,hz⟩ := nonzero_normal x y z h
  have pos : 0 < dot3 u u := by
    unfold dot3
    by_contra! nonpos
    have m₁ := mul_self_nonneg u.1
    have m₂ := mul_self_nonneg u.2.1
    have m₃ := mul_self_nonneg u.2.2
    apply hnx
    apply Prod.ext
    · exact mul_self_eq_zero.mp (le_antisymm (by linarith only [m₂,m₃,nonpos]) m₁)
    · apply Prod.ext
      · exact mul_self_eq_zero.mp (le_antisymm (by linarith only [m₁,m₃,nonpos]) m₂)
      · exact mul_self_eq_zero.mp (le_antisymm (by linarith only [m₁,m₂,nonpos]) m₃)
  let s := Real.sqrt (dot3 u u)
  refine ⟨scale3 (s⁻¹) u,?_,by rw [dot3_scale,hx,mul_zero],
    by rw [dot3_scale,hy,mul_zero],by rw [dot3_scale,hz,mul_zero]⟩
  calc
    _ = s⁻¹^2 * dot3 u u := by simp only [dot3,scale3]; ring
    _ = 1 := by rw [inv_pow,show s^2 = dot3 u u from Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']

end

#print axioms imaginary_cycle
#print axioms unit_normal

end LOCC.QuquartTree
