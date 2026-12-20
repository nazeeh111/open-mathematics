import Bar
import SixSpace
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

namespace LOCC.Six
open Matrix Complex LOCC.QuquartTree
noncomputable section

def skew (a b c d e f : ℂ) : Gate :=
  !![0,a,b,c; -a,0,d,e; -b,-d,0,f; -c,-e,-f,0]

def J (x : V) : Gate := skew x.1 x.2.1 x.2.2 (star x.2.2) (-star x.2.1) (star x.1)

def unskew (M : Gate) : V := (M 0 1,M 0 2,M 0 3)

theorem four : ∀ i : First, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide

theorem unskew_J (x : V) : unskew (J x) = x := by simp [unskew,J,skew]

theorem J_injective : Function.Injective J :=
  Function.LeftInverse.injective (show Function.LeftInverse unskew J from unskew_J)

theorem skew_transpose (a b c d e f : ℂ) :
    (skew a b c d e f)ᵀ = -skew a b c d e f := by
  apply Matrix.ext
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    simp [skew]

theorem J_transpose (x : V) : (J x)ᵀ = -J x := skew_transpose _ _ _ _ _ _

theorem J_bar (x : V) : bar (J x) = -(J x)ᴴ := by
  have eq := congrArg bar (J_transpose x)
  rw [bar_of_transpose] at eq
  rw [eq]
  simp [bar]

theorem J_add (x y : V) : J (x+y) = J x+J y := by
  apply Matrix.ext
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    simp [J,skew] <;> ring

theorem J_smul (c : ℝ) (x : V) : J (c • x) = (c:ℂ) • J x := by
  apply Matrix.ext
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    simp [J,skew,Complex.real_smul]

theorem J_zero : J 0 = 0 := by
  have h := J_smul 0 0
  simpa using h

theorem J_sub (x y : V) : J (x-y) = J x-J y := by
  rw [sub_eq_add_neg,J_add,← neg_one_smul ℝ y,J_smul]
  simp [sub_eq_add_neg]

set_option maxHeartbeats 4000000 in
theorem J_square (x : V) : J x * (J x)ᴴ = (dot x x:ℂ) • (1 : Gate) := by
  apply Matrix.ext
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    apply Complex.ext <;>
    simp [J,skew,dot,ip,Matrix.mul_apply,Fin.sum_univ_four,mul_re,mul_im] <;> ring

theorem J_reverse_square (x : V) : (J x)ᴴ * J x = (dot x x:ℂ) • (1 : Gate) := by
  have eq := congrArg bar (J_square x)
  rw [bar_mul,← bar_adjoint,J_bar,conjTranspose_neg,conjTranspose_conjTranspose,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg,bar_scale,bar_unit] at eq
  simpa using eq

theorem J_unit {x : V} (h : dot x x = 1) : (J x)ᴴ * J x = 1 := by
  rw [J_reverse_square,h,Complex.ofReal_one,one_smul]

theorem J_unit' {x : V} (h : dot x x = 1) : J x * (J x)ᴴ = 1 := by
  rw [J_square,h,Complex.ofReal_one,one_smul]

theorem clifford (x y : V) :
    J x * (J y)ᴴ + J y * (J x)ᴴ = (2*(dot x y:ℂ)) • (1 : Gate) := by
  have expansion : dot (x+y) (x+y) = dot x x + dot y y + 2*dot x y := by
    rw [dot_add,dot_add',dot_add',dot_comm y x]; ring
  have eq := J_square (x+y)
  rw [J_add,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    J_square,J_square,expansion,Complex.ofReal_add,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_ofNat,add_smul,add_smul] at eq
  apply add_left_cancel (a := ((dot x x:ℂ) • (1:Gate)) + (dot y y:ℂ) • (1:Gate))
  rw [← eq]
  abel

theorem J_perpendicular {x y : V} (h : dot x y = 0) :
    J x * bar (J y) = -(J y * bar (J x)) := by
  have eq := clifford x y
  rw [h,Complex.ofReal_zero,mul_zero,zero_smul] at eq
  rw [J_bar,J_bar,Matrix.mul_neg,Matrix.mul_neg,neg_neg]
  exact (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq)).symm

set_option maxHeartbeats 2000000 in
theorem J_trace (x y : V) : trace (J x * (J y)ᴴ) = 4 * (dot x y:ℂ) := by
  simp only [trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_four,
    Matrix.conjTranspose_apply]
  apply Complex.ext <;> simp [J,skew,dot,ip,mul_re,mul_im] <;> ring

def gamma (w v : V) : Gate := I • (J v * (J w)ᴴ)

theorem gamma_add (w x y : V) : gamma w (x+y) = gamma w x + gamma w y := by
  rw [gamma,gamma,gamma,J_add,Matrix.add_mul,smul_add]

theorem gamma_smul (a : ℝ) (w x : V) : gamma w (a • x) = (a:ℂ) • gamma w x := by
  rw [gamma,gamma,J_smul,Matrix.smul_mul,smul_comm]

theorem gamma_hermitian {w x : V} (orth : dot w x = 0) : (gamma w x)ᴴ = gamma w x := by
  have eq := clifford w x
  rw [orth,Complex.ofReal_zero,mul_zero,zero_smul] at eq
  rw [gamma,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    eq_neg_of_add_eq_zero_left eq,Complex.star_def,conj_I,neg_smul,smul_neg,neg_neg]

theorem gamma_trace {w x : V} (orth : dot w x = 0) : trace (gamma w x) = 0 := by
  rw [gamma,trace_smul,J_trace,dot_comm,orth,Complex.ofReal_zero,mul_zero,smul_zero]

theorem gamma_product {w x y : V} (unit : dot w w = 1) (orth : dot w y = 0) :
    gamma w x * gamma w y = J x * (J y)ᴴ := by
  have eq := clifford w y
  rw [orth,Complex.ofReal_zero,mul_zero,zero_smul] at eq
  have tail : (J w)ᴴ * (J y * (J w)ᴴ) = -(J y)ᴴ := by
    rw [eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq),Matrix.mul_neg,
      ← Matrix.mul_assoc,J_unit unit,Matrix.one_mul]
  rw [gamma,gamma,Matrix.smul_mul,Matrix.mul_smul,smul_smul,I_mul_I,neg_smul,
    one_smul,Matrix.mul_assoc,tail,Matrix.mul_neg,neg_neg]

theorem gamma_respects {w x : V} (_unit : dot w w = 1) (orth : dot w x = 0) :
    J w * bar (gamma w x) = gamma w x * J w := by
  rw [gamma,bar_scale,bar_mul,← bar_adjoint,J_bar,J_bar,conjTranspose_neg,
    conjTranspose_conjTranspose,Matrix.neg_mul,Matrix.mul_neg,neg_neg,
    Complex.star_def,conj_I,Matrix.mul_smul,Matrix.smul_mul,neg_smul]
  have eq := clifford w x
  rw [orth,Complex.ofReal_zero,mul_zero,zero_smul] at eq
  rw [← Matrix.mul_assoc,eq_neg_of_add_eq_zero_left eq,Matrix.neg_mul,
    smul_neg,neg_neg]

end
#print axioms J_square
#print axioms clifford
#print axioms gamma_product
end LOCC.Six
