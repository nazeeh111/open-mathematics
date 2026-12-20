import QuquartTree
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The sign change for the real part of a three-block Gram trace.
Only trace cyclicity and the Clifford anticommutator are needed.
-/

namespace LOCC.QuquartTree
open Matrix
noncomputable section

def axis (N : Gate) : Prop := Nᴴ = N ∧ N * N = 1 ∧ trace N = 0

def anti (X Y : Gate) (d : ℝ) : Prop := X * Y + Y * X = (2*(d : ℂ)) • (1 : Gate)

def halfProjector (N : Gate) : Gate := (1/2 : ℂ) • ((1 : Gate)+N)

def cycle (P Q R F : Gate) : ℝ :=
  (trace (F * P * F * Q * F * R)).re

theorem anti.symm {X Y : Gate} {d : ℝ} (h : anti X Y d) : anti Y X d :=
  (add_comm _ _).trans h

theorem axis.neg {X : Gate} (h : axis X) : axis (-X) := by
  unfold axis
  simp [h.1,h.2.1,h.2.2]

theorem anti.neg {X Y : Gate} {d : ℝ} (h : anti X Y d) : anti (-X) Y (-d) := by
  unfold anti at *
  rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_add, h, Complex.ofReal_neg,
    mul_neg, neg_smul]

theorem anti_trace {X Y : Gate} {d : ℝ} (h : anti X Y d) : trace (X * Y) = 4*d := by
  have eq := congrArg Matrix.trace h
  rw [trace_add,trace_mul_comm Y X,trace_smul,trace_one,Fintype.card_fin,
    smul_eq_mul] at eq
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  calc
    _ = trace (X * Y) + trace (X * Y) := by ring
    _ = _ := by rw [eq]; ring

theorem cubic_trace_zero {X Y Z : Gate} {d : ℝ}
    (hx : axis X) (hy : axis Y) (hz : axis Z) (h : anti X Z d) :
    (trace (X * Y * Z)).re = 0 := by
  have pair : trace (X*Y*Z) + star (trace (X*Y*Z)) = 0 := calc
    _ = trace (X*Y*Z) + trace ((X*Y*Z)ᴴ) := by rw [trace_conjTranspose]
    _ = trace ((Z*X + X*Z)*Y) := by
      rw [conjTranspose_mul,conjTranspose_mul,hx.1,hy.1,hz.1,Matrix.add_mul,
         trace_add,trace_mul_comm (X*Y) Z,trace_mul_comm Z (Y*X)]
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm X (Z*Y),Matrix.mul_assoc,← Matrix.mul_assoc Y X Z,trace_mul_comm (Y*X) Z]
    _ = 0 := by
      rw [h.symm,Matrix.smul_mul,Matrix.one_mul,trace_smul,hy.2.2,smul_zero]
  have eq := congrArg Complex.re pair
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.zero_re] at eq
  linarith only [eq]

theorem cycle_center {X Y Z : Gate} {a b c : ℝ}
    (hx : axis X) (hy : axis Y) (hz : axis Z)
    (hxy : anti X Y a) (hyz : anti Y Z b) (hxz : anti X Z c) :
    cycle (halfProjector X) (halfProjector Y) (halfProjector Z) 1 =
      (1+a+b+c)/2 := by
  have value :
      trace (halfProjector X * halfProjector Y * halfProjector Z) =
        ((1+(a:ℂ)+b+c)/2 + trace (X*Y*Z)/8) := by
    simp only [halfProjector,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
      Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,trace_smul,trace_add,trace_one,
      Fintype.card_fin,hx.2.2,hy.2.2,hz.2.2,anti_trace hxy,anti_trace hyz,
      anti_trace hxz,smul_eq_mul]
    ring
  simp only [cycle,Matrix.one_mul,Matrix.mul_one,value]
  have cube := cubic_trace_zero hx hy hz hxz
  simp [Complex.div_re,Complex.normSq_apply,cube]

theorem endpoint_projection {H X : Gate} {d : ℝ} (hh : axis H)
    (h : anti H X d) :
    ((1 : Gate)+H) * halfProjector X * (1+H) =
      (1+(d:ℂ)) • ((1 : Gate)+H) := by
  let F := (1 : Gate)+H
  have fh : F * H = F := by
    simp only [F,Matrix.add_mul,Matrix.one_mul,hh.2.1,add_comm]
  have ff : F * F = (2 : ℂ) • F := calc
    _ = F * (1+H) := rfl
    _ = _ := by rw [Matrix.mul_add,Matrix.mul_one,fh,two_smul]
  have sandwich : F * X * F = (2*(d:ℂ)) • F := calc
    _ = F * X * (1+H) := rfl
    _ = F * (H*X+X*H) := by
      rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_add,← Matrix.mul_assoc F H,
        fh,Matrix.mul_assoc]
    _ = _ := by rw [h,Matrix.mul_smul,Matrix.mul_one]
  change F * halfProjector X * F = (1+(d:ℂ)) • F
  rw [halfProjector,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add F 1 X,Matrix.mul_one,
    Matrix.add_mul F (F*X) F,ff,sandwich,← add_smul,smul_smul]
  congr 1
  ring

theorem endpoint_trace {H X : Gate} {d : ℝ} (hh : axis H)
    (hx : axis X) (h : anti H X d) :
    trace (((1 : Gate)+H) * halfProjector X) = 2*(1+(d:ℂ)) := by
  simp only [halfProjector,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_one,trace_smul,trace_add,hh.2.2,hx.2.2,
    anti_trace h,trace_one,Fintype.card_fin,smul_eq_mul]
  ring

theorem cycle_endpoint {H X Y Z : Gate} {a b c : ℝ}
    (hh : axis H) (hz : axis Z)
    (hx : anti H X a) (hy : anti H Y b) (h : anti H Z c) :
    cycle (halfProjector X) (halfProjector Y) (halfProjector Z) (1+H) =
      2*(1+a)*(1+b)*(1+c) := by
  rw [cycle,endpoint_projection hh hx, Matrix.smul_mul,Matrix.smul_mul,
    endpoint_projection hh hy, Matrix.smul_mul, Matrix.smul_mul,trace_smul,trace_smul,
    endpoint_trace hh hz h]
  simp only [smul_eq_mul,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul,
    ← Complex.ofReal_ofNat,Complex.ofReal_re]
  ring

/-- The real trace changes sign on each side of the identity filter. -/
theorem cycle_signs {H X Y Z : Gate} {a b c u v w : ℝ}
    (hh : axis H) (hx : axis X) (hy : axis Y) (hz : axis Z)
    (hxy : anti X Y a) (hyz : anti Y Z b) (hxz : anti X Z c)
    (negative : 1+a+b+c < 0)
    (hu : anti H X u) (hv : anti H Y v) (hw : anti H Z w)
    (mu : -1 ≤ u ∧ u ≤ 1) (mv : -1 ≤ v ∧ v ≤ 1) (mw : -1 ≤ w ∧ w ≤ 1) :
    let f := cycle (halfProjector X) (halfProjector Y) (halfProjector Z)
    f 1 < 0 ∧ 0 ≤ f (1-H) ∧ 0 ≤ f (1+H) := by
  dsimp only
  rw [cycle_center hx hy hz hxy hyz hxz,sub_eq_add_neg,
    cycle_endpoint hh.neg hz hu.neg hv.neg hw.neg,
    cycle_endpoint hh hz hu hv hw]
  refine ⟨by linarith only [negative],?_,?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith only [mu.2]))
      (by linarith only [mv.2])) (by linarith only [mw.2])
  · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith only [mu.1]))
      (by linarith only [mv.1])) (by linarith only [mw.1])

end

#print axioms cycle_signs

end LOCC.QuquartTree
