import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import SixSpace
import TransferSpectrum
import Mathlib.Tactic.FieldSimp

/-!
Relate a complex coordinate (as a real plane) to the elementary 2×2 proofs.
-/

namespace LOCC.Six
open Complex LOCC.NodeWinding LOCC.Transfer
noncomputable section

def point (x : ℂ) : Point := (x.re,x.im)
def number (x : Point) : ℂ := ⟨x.1,x.2⟩

@[simp] theorem number_point (x : ℂ) : number (point x) = x := rfl
@[simp] theorem point_number (x : Point) : point (number x) = x := rfl
@[simp] theorem point_zero : point 0 = (0,0) := rfl
@[simp] theorem number_zero : number (0,0) = 0 := rfl

theorem point_injective : Function.Injective point :=
  Function.LeftInverse.injective (show Function.LeftInverse number point from number_point)

theorem number_injective : Function.Injective number :=
  Function.LeftInverse.injective (show Function.LeftInverse point number from point_number)

theorem point_nz {x : ℂ} : NonzeroPoint (point x) ↔ x ≠ 0 := by
  constructor
  · rintro h rfl
    simp [NonzeroPoint] at h
  · intro h
    by_contra! z
    unfold NonzeroPoint at z
    push_neg at z
    exact h (Complex.ext z.1 z.2)

theorem number_nz {x : Point} : number x ≠ 0 ↔ NonzeroPoint x := by
  rw [← point_nz,point_number]

theorem point_turn (x : ℂ) : point (I*x) = turn (point x) := by
  simp [point,turn]

theorem point_scale (a : ℝ) (x : ℂ) : point (a • x) = scale a (point x) := by
  simp [point,scale]

theorem from_re_im (x : ℂ) : x.re • (1:ℂ)+x.im • I = x := by
  apply Complex.ext <;> simp

theorem apply_coords (L : PairMap) (x : ℂ) :
    L x = x.re • L 1 + x.im • L I := by
  calc
    _ = L (x.re • (1:ℂ)+x.im • I) := by rw [from_re_im]
    _ = _ := by rw [map_add,map_smul,map_smul]

def coordMatrix (L : PairMap) : BilinearTwo :=
  ⟨(L 1).re,(L I).re,(L 1).im,(L I).im⟩

theorem coord_mv (L : PairMap) (x : ℂ) :
    mv (coordMatrix L) (point x) = point (L x) := by
  rw [apply_coords L x]
  simp [coordMatrix,mv,point,mul_comm]

theorem coord_mv' (L : PairMap) (x : Point) :
    mv (coordMatrix L) x = point (L (number x)) := by rw [← coord_mv,point_number]

theorem coord_eval (L : PairMap) (x y : Point) :
    evaluate (coordMatrix L) x y = ip (number x) (L (number y)) := by
  rw [apply_coords L (number y)]
  simp [coordMatrix,evaluate,ip,number,mul_comm]

theorem coord_injective {L : PairMap} (h : Function.Injective L) :
    Function.Injective (mv (coordMatrix L)) := by
  intro x y eq
  rw [coord_mv',coord_mv'] at eq
  exact number_injective (h (point_injective eq))

theorem coord_affine (L : PairMap) (a b : ℝ) (x : ℂ) :
    mv (affine (coordMatrix L) a b) (point x) = point (a • L x + b • x) := by
  rw [apply_coords L x]
  simp [coordMatrix,mv,point,affine]
  constructor <;> ring

theorem coord_eigen {L : PairMap} {r : ℝ} {x : Point}
    (h : eigen (coordMatrix L) r x) :
    number x ≠ 0 ∧ L (number x) = r • number x := by
  refine ⟨number_nz.mpr h.1,point_injective ?_⟩
  rw [← coord_mv,point_number,point_scale,point_number,h.2]

theorem coord_dual {F G : PairMap} (dual : ∀ x y, ip (F x) y = ip x (G y)) :
    tr (coordMatrix F) = coordMatrix G := by
  have h₁ := dual 1 1
  have h₂ := dual 1 I
  have h₃ := dual I 1
  have h₄ := dual I I
  simp [ip] at h₁ h₂ h₃ h₄
  simp only [tr,coordMatrix,h₁,h₂,h₃,h₄]

theorem coord_scalar {L : PairMap} (h : ¬ Nonscalar (coordMatrix L)) :
    ∃ r : ℝ, ∀ x : ℂ, L x = r • x := by
  simp only [Nonscalar,coordMatrix] at h
  push_neg at h
  obtain ⟨a,b,c⟩ := h
  refine ⟨(L 1).re,fun x => ?_⟩
  rw [apply_coords L x]
  apply Complex.ext <;> simp [a,b,c] <;> ring

theorem skew_pair_map {L : PairMap} (h : ∀ x : ℂ, ip (L x) x = 0) :
    ∀ x, L x = (L 1).im • (I*x) := by
  have h₁ := h 1
  have h₂ := h I
  have h₃ := h (1+I)
  simp [ip,map_add] at h₁ h₂ h₃
  have h₄ : (L I).re = -(L 1).im := by linarith only [h₁,h₂,h₃]
  intro x
  rw [apply_coords L x]
  apply Complex.ext <;> simp [h₁,h₂,h₄] <;> ring

theorem pair_surj {L : PairMap} (inj : Function.Injective L) :
    Function.Surjective L := LinearMap.surjective_of_injective inj

theorem ip_real_mul (x y : ℂ) (h : ip (I*x) y = 0) (hx : x ≠ 0) :
    ∃ r : ℝ, y = r • x := by
  simp [ip] at h
  by_cases z : x.re = 0
  · have other : x.im ≠ 0 := by
      intro n
      exact hx (Complex.ext z n)
    have hy : y.re = 0 := by
      apply (mul_eq_zero.mp (show x.im*y.re=0 from ?_)).resolve_left other
      rw [z] at h
      linarith only [h]
    refine ⟨y.im/x.im,?_⟩
    apply Complex.ext <;> simp [z,hy,other]
  · refine ⟨y.re/x.re,?_⟩
    apply Complex.ext
    · simp [z]
    · simp only [smul_im,smul_eq_mul]
      field_simp
      nlinarith only [h]

theorem ip_two_zero {x y : ℂ} (hx : x ≠ 0) (q : ip x y = 0) (d : ip (I*x) y = 0) :
    y = 0 := by
  obtain ⟨r,e⟩ := ip_real_mul x y d hx
  rw [e,ip_comm,ip_smul] at q
  have hr := (mul_eq_zero.mp q).resolve_right (mt (ip_eq_zero x).mp hx)
  rw [e,hr,zero_smul]

theorem line_from_area {x y : ℂ} (d : ip (I*x) y = 0) :
    ∃ z : ℂ, z ≠ 0 ∧ ip z x = 0 ∧ ip z y = 0 := by
  have skew (t : ℂ) : ip (I*t) t = 0 := by
    have e := ip_J t t
    rw [ip_comm t] at e
    linarith
  by_cases a : x = 0
  · by_cases b : y = 0
    · exact ⟨1,one_ne_zero,by simp [a,ip],by simp [b,ip]⟩
    · exact ⟨I*y,mul_ne_zero I_ne_zero b,by simp [a,ip],skew y⟩
  · exact ⟨I*x,mul_ne_zero I_ne_zero a,skew x,d⟩

end
#print axioms coord_eigen
#print axioms line_from_area
end LOCC.Six
