import Exterior
import UnitaryReduction

/-! The real exterior-square action derived from a Pfaffian identity.
    No surjectivity statement about the spin representation is needed. -/

namespace LOCC.Six
open Matrix Complex LOCC.QuquartTree
noncomputable section

def pf (M : Gate) : ℂ :=
  M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

def sharp (M : Gate) : Gate :=
  skew (-M 2 3) (M 1 3) (-M 1 2) (-M 0 3) (M 0 2) (-M 0 1)

theorem skew_repr {M : Gate} (h : Mᵀ = -M) :
    M = skew (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) := by
  have e (i j : First) : M j i = -M i j := congrArg (fun X : Gate => X i j) h
  have d (i : First) : M i i = 0 := by
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    rw [two_mul,mul_zero]
    exact eq_neg_iff_add_eq_zero.mp (e i i)
  apply Matrix.ext
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    simp [skew,d,e 0 1,e 0 2,e 0 3,e 1 2,e 1 3,e 2 3]

set_option maxHeartbeats 2000000 in
theorem skew_sharp {M : Gate} (h : Mᵀ = -M) : M * sharp M = pf M • (1:Gate) := by
  rw [skew_repr h]
  apply Matrix.ext
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    simp [sharp,skew,pf,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

theorem sharp_to_J {M : Gate} (h : Mᵀ = -M) (eq : sharp M = Mᴴ) : J (unskew M) = M := by
  have a := congrArg (fun T : Gate => T 1 0) eq
  have b := congrArg (fun T : Gate => T 2 0) eq
  have c := congrArg (fun T : Gate => T 3 0) eq
  simp [sharp,skew] at a b c
  calc
    _ = skew (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) := by
      unfold J unskew
      simp [a,← b,c]
    _ = M := (skew_repr h).symm

theorem pf_J (x : V) : pf (J x) = (dot x x:ℂ) := by
  apply Complex.ext <;> simp [pf,J,skew,dot,ip,mul_re,mul_im]
  ring

/-- Expansion of a four-dimensional determinant along the first row. -/
private theorem det_four (U : Gate) :
    det U =
    U 0 0 * (U 1 1*U 2 2*U 3 3 - U 1 1*U 2 3*U 3 2 -
             U 1 2*U 2 1*U 3 3 + U 1 2*U 2 3*U 3 1 +
             U 1 3*U 2 1*U 3 2 - U 1 3*U 2 2*U 3 1) -
    U 0 1 * (U 1 0*U 2 2*U 3 3 - U 1 0*U 2 3*U 3 2 -
             U 1 2*U 2 0*U 3 3 + U 1 2*U 2 3*U 3 0 +
             U 1 3*U 2 0*U 3 2 - U 1 3*U 2 2*U 3 0) +
    U 0 2 * (U 1 0*U 2 1*U 3 3 - U 1 0*U 2 3*U 3 1 -
             U 1 1*U 2 0*U 3 3 + U 1 1*U 2 3*U 3 0 +
             U 1 3*U 2 0*U 3 1 - U 1 3*U 2 1*U 3 0) -
    U 0 3 * (U 1 0*U 2 1*U 3 2 - U 1 0*U 2 2*U 3 1 -
             U 1 1*U 2 0*U 3 2 + U 1 1*U 2 2*U 3 0 +
             U 1 2*U 2 0*U 3 1 - U 1 2*U 2 1*U 3 0) := by
  rw [det_succ_row_zero,Fin.sum_univ_four]
  simp only [det_fin_three,submatrix_apply]
  change ((-1:ℂ)^0 * U 0 0) * (U 1 1*U 2 2*U 3 3 - U 1 1*U 2 3*U 3 2 -
             U 1 2*U 2 1*U 3 3 + U 1 2*U 2 3*U 3 1 +
             U 1 3*U 2 1*U 3 2 - U 1 3*U 2 2*U 3 1) +
    ((-1:ℂ)^1 * U 0 1) * (U 1 0*U 2 2*U 3 3 - U 1 0*U 2 3*U 3 2 -
             U 1 2*U 2 0*U 3 3 + U 1 2*U 2 3*U 3 0 +
             U 1 3*U 2 0*U 3 2 - U 1 3*U 2 2*U 3 0) +
    ((-1:ℂ)^2 * U 0 2) * (U 1 0*U 2 1*U 3 3 - U 1 0*U 2 3*U 3 1 -
             U 1 1*U 2 0*U 3 3 + U 1 1*U 2 3*U 3 0 +
             U 1 3*U 2 0*U 3 1 - U 1 3*U 2 1*U 3 0) +
    ((-1:ℂ)^3 * U 0 3) * (U 1 0*U 2 1*U 3 2 - U 1 0*U 2 2*U 3 1 -
             U 1 1*U 2 0*U 3 2 + U 1 1*U 2 2*U 3 0 +
             U 1 2*U 2 0*U 3 1 - U 1 2*U 2 1*U 3 0) = _
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem pf_action (U : Gate) (a b c d e f : ℂ) :
    pf (U * skew a b c d e f * Uᵀ) = det U * pf (skew a b c d e f) := by
  rw [det_four]
  simp only [pf,Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply]
  simp [skew]
  ring

theorem unit_transpose {U : Gate} (unit : Uᴴ*U=1) : Uᵀ*(Uᵀ)ᴴ=1 := by
  have eq := congrArg Matrix.transpose unit
  rw [transpose_mul,transpose_one] at eq
  exact eq

theorem unskew_add (A B : Gate) : unskew (A+B) = unskew A + unskew B := rfl

theorem unskew_real (a : ℝ) (X : Gate) : unskew ((a:ℂ) • X) = a • unskew X := by
  simp [unskew,Complex.real_smul]

def act (U : Gate) : End where
  toFun x := unskew (U*J x*Uᵀ)
  map_add' x y := by rw [J_add,Matrix.mul_add,Matrix.add_mul,unskew_add]
  map_smul' a x := by
    rw [J_smul,Matrix.mul_smul,Matrix.smul_mul,unskew_real]
    rfl

theorem action_J {U : Gate} (h : Special U) (x : V) : J (act U x) = U*J x*Uᵀ := by
  by_cases z : x = 0
  · rw [z,map_zero,J_zero,Matrix.mul_zero,Matrix.zero_mul]
  let Y := U*J x*Uᵀ
  have skewY : Yᵀ = -Y := by
    unfold Y
    rw [transpose_mul,transpose_mul,transpose_transpose,J_transpose,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  have pfY : pf Y = (dot x x:ℂ) := by
    change pf (U*skew _ _ _ _ _ _*Uᵀ) = _
    rw [pf_action,h.2,one_mul]
    exact pf_J x
  have unitT : (Uᵀ)ᴴ * Uᵀ = 1 := Matrix.mul_eq_one_comm.mp (unit_transpose h.1)
  have norm : Yᴴ * Y = (dot x x : ℂ) • (1:Gate) := by
    simp only [Y,conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,h.1,Matrix.one_mul,
      ← Matrix.mul_assoc (J x)ᴴ (J x),J_reverse_square,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,unitT]
  have eq : (dot x x:ℂ) • sharp Y = (dot x x:ℂ) • Yᴴ := calc
    _ = (Yᴴ * Y) * sharp Y := by rw [norm,Matrix.smul_mul,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.mul_assoc,skew_sharp skewY,pfY,Matrix.mul_smul,Matrix.mul_one]
  have nz : (dot x x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (dot_zero_iff x).mp z)
  exact sharp_to_J skewY (smul_right_injective _ nz eq)

theorem act_one (x : V) : act 1 x = x := by
  apply J_injective
  rw [action_J Special.one,transpose_one,Matrix.one_mul,Matrix.mul_one]

theorem act_mul {U V : Gate} (hu : Special U) (hv : Special V) (x : LOCC.Six.V) :
    act (U*V) x = act U (act V x) := by
  apply J_injective
  rw [action_J (hu.mul hv),action_J hu,action_J hv,transpose_mul]
  simp only [Matrix.mul_assoc]

theorem act_adjoint {U : Gate} (h : Special U) (x : V) :
    act Uᴴ (act U x) = x := by rw [← act_mul h.adjoint h,h.1,act_one]

theorem act_adjoint' {U : Gate} (h : Special U) (x : V) :
    act U (act Uᴴ x) = x := by
  rw [← act_mul h h.adjoint,Matrix.mul_eq_one_comm.mp h.1,act_one]

theorem act_isometry {U : Gate} (h : Special U) (x y : V) :
    dot (act U x) (act U y) = dot x y := by
  have eq : trace (J (act U x) * (J (act U y))ᴴ) = trace (J x * (J y)ᴴ) := by
    rw [action_J h,action_J h,conjTranspose_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ (Uᵀ)ᴴ,unit_transpose h.1,Matrix.one_mul,
      trace_mul_comm U,Matrix.mul_assoc,Matrix.mul_assoc,h.1,Matrix.mul_one]
  rw [J_trace,J_trace] at eq
  exact Complex.ofReal_injective (mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num) eq)

theorem act_dual {U : Gate} (h : Special U) (x y : V) :
    dot (act U x) y = dot x (act Uᴴ y) := by
  rw [← act_isometry h x (act Uᴴ y),act_adjoint' h]

end
#print axioms pf_action
#print axioms action_J
#print axioms act_isometry
end LOCC.Six
