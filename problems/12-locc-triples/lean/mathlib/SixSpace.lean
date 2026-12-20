import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Real six-space in the three complex coordinates of a conjugate-Hodge-fixed
    skew form. The real scalar product on a single coordinate is written ip. -/

namespace LOCC.Six
open Complex
noncomputable section

abbrev V := ℂ × ℂ × ℂ
abbrev PairMap := ℂ →ₗ[ℝ] ℂ
abbrev End := V →ₗ[ℝ] V

def ip (x y : ℂ) : ℝ := x.re*y.re + x.im*y.im
def dot (x y : V) : ℝ := ip x.1 y.1 + ip x.2.1 y.2.1 + ip x.2.2 y.2.2

theorem ip_comm (x y : ℂ) : ip x y = ip y x := by unfold ip; ring

theorem ip_add (x y z : ℂ) : ip (x+y) z = ip x z + ip y z := by
  simp only [ip,add_re,add_im]; ring

theorem ip_sub (x y z : ℂ) : ip (x-y) z = ip x z - ip y z := by
  simp only [ip,sub_re,sub_im]; ring

theorem ip_smul (a : ℝ) (x y : ℂ) : ip (a • x) y = a * ip x y := by
  simp [ip]; ring

theorem ip_J (x y : ℂ) : ip (I*x) y = -ip x (I*y) := by
  simp [ip]

theorem ip_self (x : ℂ) : ip x x = Complex.normSq x := by
  simp [ip,Complex.normSq_apply]

theorem ip_eq_zero (x : ℂ) : ip x x = 0 ↔ x = 0 := by
  rw [ip_self,Complex.normSq_eq_zero]

theorem dot_comm (x y : V) : dot x y = dot y x := by
  simp only [dot,ip_comm y.1 x.1,ip_comm y.2.1 x.2.1,ip_comm y.2.2 x.2.2]

theorem dot_add (x y z : V) : dot (x+y) z = dot x z + dot y z := by
  simp only [dot,Prod.fst_add,Prod.snd_add,ip_add]; ring

theorem dot_add' (x y z : V) : dot x (y+z) = dot x y + dot x z := by
  rw [dot_comm,dot_add,dot_comm y,dot_comm z]

theorem dot_sub (x y z : V) : dot (x-y) z = dot x z - dot y z := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub,ip_sub]; ring

theorem dot_sub' (x y z : V) : dot x (y-z) = dot x y - dot x z := by
  rw [dot_comm,dot_sub,dot_comm y,dot_comm z]

theorem dot_smul (a : ℝ) (x y : V) : dot (a • x) y = a * dot x y := by
  change ip (a • x.1) y.1 + ip (a • x.2.1) y.2.1 + ip (a • x.2.2) y.2.2 =
    a * (ip x.1 y.1 + ip x.2.1 y.2.1 + ip x.2.2 y.2.2)
  rw [ip_smul,ip_smul,ip_smul,mul_add,mul_add]

theorem dot_smul' (a : ℝ) (x y : V) : dot x (a • y) = a * dot x y := by
  rw [dot_comm,dot_smul,dot_comm]

@[simp] theorem dot_zero (x : V) : dot x 0 = 0 := by simp [dot,ip]
@[simp] theorem zero_dot (x : V) : dot 0 x = 0 := by simp [dot,ip]

theorem dot_nonneg (x : V) : 0 ≤ dot x x := by
  unfold dot
  rw [ip_self,ip_self,ip_self]
  exact add_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) (normSq_nonneg _)

theorem dot_zero_iff (x : V) : dot x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold dot at h
    rw [ip_self,ip_self,ip_self] at h
    have m := normSq_nonneg x.1
    have n := normSq_nonneg x.2.1
    have k := normSq_nonneg x.2.2
    exact Prod.ext (Complex.normSq_eq_zero.mp (by linarith only [m,n,k,h]))
      (Prod.ext (Complex.normSq_eq_zero.mp (by linarith only [m,n,k,h]))
        (Complex.normSq_eq_zero.mp (by linarith only [m,n,k,h])))
  · rintro rfl
    exact dot_zero _

def functional (w : V) : V →ₗ[ℝ] ℝ where
  toFun x := dot x w
  map_add' x y := dot_add x y w
  map_smul' a x := dot_smul a x w

theorem nonzero_kernel {X Y : Type} [AddCommGroup X] [Module ℝ X] [Module.Finite ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [Module.Finite ℝ Y]
    (T : X →ₗ[ℝ] Y) (size : Module.finrank ℝ Y < Module.finrank ℝ X) :
    ∃ x : X, x ≠ 0 ∧ T x = 0 := by
  by_contra! bad
  have inj : Function.Injective T := by
    intro x y eq
    by_contra hne
    exact bad (x-y) (sub_ne_zero.mpr hne) (by rw [map_sub,eq,sub_self])
  exact (not_le_of_gt size) (LinearMap.finrank_le_finrank_of_injective inj)

theorem unit_kernel {Y : Type} [AddCommGroup Y] [Module ℝ Y] [Module.Finite ℝ Y]
    (T : V →ₗ[ℝ] Y) (size : Module.finrank ℝ Y < 6) :
    ∃ x : V, dot x x = 1 ∧ T x = 0 := by
  have dimension : Module.finrank ℝ V = 6 := by
    simp [V,Module.finrank_prod,Complex.finrank_real_complex]
  obtain ⟨x,ne,hx⟩ := nonzero_kernel T (by rw [dimension]; exact size)
  have nz := mt (dot_zero_iff x).mp ne
  have h : 0 < dot x x := lt_of_le_of_ne (dot_nonneg x) (Ne.symm nz)
  refine ⟨(Real.sqrt (dot x x))⁻¹ • x,?_,by rw [map_smul,hx,smul_zero]⟩
  rw [dot_smul,dot_smul',← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt h.le,
    inv_mul_cancel₀ nz]

theorem dot_normalize {x : V} (ne : x ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ dot (a • x) (a • x) = 1 := by
  have nz := mt (dot_zero_iff x).mp ne
  have h : 0 < dot x x := lt_of_le_of_ne (dot_nonneg x) (Ne.symm nz)
  refine ⟨(Real.sqrt (dot x x))⁻¹,(inv_pos.mpr (Real.sqrt_pos.mpr h)).ne',?_⟩
  rw [dot_smul,dot_smul',← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt h.le,
    inv_mul_cancel₀ nz]

/-- A real plane with an oriented orthonormal coordinate. -/
structure Plane where
  lift : ℂ →ₗ[ℝ] V
  coord : V →ₗ[ℝ] ℂ
  project : ∀ a, coord (lift a) = a
  dual : ∀ a x, dot (lift a) x = ip a (coord x)

theorem Plane.isometry (P : Plane) (x y : ℂ) :
    dot (P.lift x) (P.lift y) = ip x y := by rw [P.dual,P.project]

theorem Plane.injective (P : Plane) : Function.Injective P.lift :=
  Function.LeftInverse.injective (show Function.LeftInverse P.coord P.lift from P.project)

def Plane.rot (P : Plane) (x : V) : V := P.lift (I*P.coord x)

theorem Plane.rot_skew (P : Plane) (x y : V) :
    dot (P.rot x) y = -dot x (P.rot y) := by
  rw [rot,rot,dot_comm x,P.dual,P.dual,ip_J,ip_comm (I*P.coord y)]

theorem Plane.rot_self (P : Plane) (x : V) : dot (P.rot x) x = 0 := by
  have h := P.rot_skew x x
  rw [dot_comm x] at h
  linarith only [h]

end
#print axioms unit_kernel
end LOCC.Six
