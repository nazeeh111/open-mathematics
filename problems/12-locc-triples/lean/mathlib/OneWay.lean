import Conjugations
import Pairwise

namespace LOCC.QuquartTree
open Matrix
noncomputable section

structure PairForm (A B X : Gate) : Prop where
  skew : Xᵀ = -X
  unit : Xᴴ * X = 1
  opposite : B * Aᴴ * X + X * (B * Aᴴ)ᵀ = 0

def pullForm (A B X : Gate) : Gate := Aᴴ * X * bar B

theorem pull_conjugation {A B X : Gate} (ua : Aᴴ*A=1) (ub : Bᴴ*B=1)
    (pair : PairForm A B X) : ConjugationMatrix (pullForm A B X) := by
  have right : Bᵀ * bar B = 1 := by
    rw [show Bᵀ = bar Bᴴ by simp [bar]]
    rw [← bar_mul,ub,bar_unit]
  have eq : Bᴴ * (B*Aᴴ*X + X*(B*Aᴴ)ᵀ) * bar B = 0 := by
    rw [pair.opposite,Matrix.mul_zero,Matrix.zero_mul]
  rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc Bᴴ (B*Aᴴ) X,
    ← Matrix.mul_assoc Bᴴ B Aᴴ,ub,Matrix.one_mul,transpose_mul,
    Matrix.mul_assoc Bᴴ (X*_),
    Matrix.mul_assoc X,Matrix.mul_assoc _ Bᵀ (bar B),right,Matrix.mul_one] at eq
  have op : Aᴴ * X * bar B = -(Bᴴ * X * bar A) := by
    rw [Matrix.mul_assoc Bᴴ X]
    exact eq_neg_of_add_eq_zero_left eq
  constructor
  · rw [pullForm,transpose_mul,transpose_mul,pair.skew,bar_transpose,Matrix.neg_mul,
      Matrix.mul_neg,← Matrix.mul_assoc,op]
    rfl
  · rw [pullForm,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    have unA := Matrix.mul_eq_one_comm.mp ua
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A Aᴴ,unA,Matrix.one_mul,← Matrix.mul_assoc Xᴴ X,pair.unit,
      Matrix.one_mul]
    rw [bar_adjoint,← bar_mul,ub,bar_unit]

theorem reverse_cycle {X Y Z : Gate}
    (skewX : Xᵀ = -X) (skewY : Yᵀ = -Y) (skewZ : Zᵀ = -Z)
    (xy : X*bar Y = -(Y*bar X)) (yz : Y*bar Z = -(Z*bar Y))
    (zx : Z*bar X = -(X*bar Z)) :
    (X*bar Y*Z)ᵀ = X*bar Y*Z := by
  have trans : (bar Y)ᵀ = -bar Y := by
    change Yᴴ = _
    rw [← bar_of_transpose,skewY]
    simp [bar]
  have xz : bar Z * X = -(bar X * Z) := by
    have h := congrArg bar zx
    rw [bar_mul,bar_bar,show bar (-(X*bar Z)) = -bar (X*bar Z) by simp [bar],
      bar_mul,bar_bar] at h
    exact h
  calc
    _ = -(Z * bar Y * X) := by
      rw [transpose_mul,transpose_mul,skewX,skewZ,trans]
      simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]
    _ = Y * bar Z * X := by rw [yz,Matrix.neg_mul]
    _ = X * bar Y * Z := by
      rw [Matrix.mul_assoc,xz,Matrix.mul_neg,← Matrix.mul_assoc,xy,Matrix.neg_mul]

theorem pull_cycle {A B C X Y Z : Gate} (ub : Bᴴ*B=1) (uc : Cᴴ*C=1)
    (symm : (X*bar Y*Z)ᵀ = X*bar Y*Z) :
    (pullForm A B X * bar (pullForm B C Y) * pullForm C A Z)ᵀ =
      pullForm A B X * bar (pullForm B C Y) * pullForm C A Z := by
  have bbar : bar B * bar Bᴴ = 1 := by
    rw [← bar_mul,Matrix.mul_eq_one_comm.mp ub,bar_unit]
  have cancel : pullForm A B X * bar (pullForm B C Y) * pullForm C A Z =
      Aᴴ * (X*bar Y*Z) * bar A := by
    simp only [pullForm,bar_mul,bar_bar,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (bar B) (bar Bᴴ),bbar,Matrix.one_mul,
      ← Matrix.mul_assoc C Cᴴ,Matrix.mul_eq_one_comm.mp uc,Matrix.one_mul]
  rw [cancel,transpose_mul,transpose_mul,bar_transpose,symm,← Matrix.mul_assoc]
  rfl

theorem skew_diagonal {X : Gate} (skew : Xᵀ = -X) (v : Column) :
    vᴴ * X * bar v = 0 := by
  let M := vᴴ * X * bar v
  have trans : Mᵀ = -M := by
    unfold M
    rw [transpose_mul,transpose_mul,bar_transpose,skew,Matrix.neg_mul,Matrix.mul_neg,
      ← Matrix.mul_assoc]
    rfl
  have entry : M () () = -M () () := congrArg (fun T : Matrix Unit Unit ℂ => T () ()) trans
  change M = 0
  apply Matrix.ext
  intro i j
  cases i
  cases j
  change M () () = 0
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [two_mul,mul_zero]
  exact eq_neg_iff_add_eq_zero.mp entry

theorem pulled_orthogonal {A B X : Gate} {v : Column}
    (ua : Aᴴ*A=1) (ub : Bᴴ*B=1) (pair : PairForm A B X)
    (norm : vᴴ*v=1) (line : ∃ r : ℂ, reflected (pullForm A B X) v = r • v) :
    (A*v)ᴴ * (B*v) = 0 := by
  obtain ⟨r,hr⟩ := line
  have ne : r ≠ 0 := by
    intro z
    have eq : (reflected (pullForm A B X) v)ᴴ * reflected (pullForm A B X) v = 1 := by
      rw [reflected,conjTranspose_mul,← Matrix.mul_assoc,
        Matrix.mul_assoc _ (pullForm A B X)ᴴ (pullForm A B X),
        (pull_conjugation ua ub pair).unit,Matrix.mul_one,bar_adjoint,
        ← bar_mul,norm,bar_unit]
    rw [hr,z,zero_smul,Matrix.mul_zero] at eq
    exact zero_ne_one eq
  have image : X * bar (B*v) = r • (A*v) := calc
    _ = A * reflected (pullForm A B X) v := by
      simp only [reflected,pullForm,bar_mul,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A Aᴴ,Matrix.mul_eq_one_comm.mp ua,Matrix.one_mul]
    _ = _ := by rw [hr,Matrix.mul_smul]
  have diag := skew_diagonal pair.skew (B*v)
  rw [Matrix.mul_assoc,image,Matrix.mul_smul] at diag
  have h := (smul_eq_zero.mp diag).resolve_left ne
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
    using congrArg Matrix.conjTranspose h

/-- The one-message construction, with Alice as the original sending party. -/
theorem one_way_of_forms {U : Input} (unit : orthogonalUnitaries U) {X Y Z : Gate}
    (hx : PairForm (U 0) (U 1) X) (hy : PairForm (U 1) (U 2) Y)
    (hz : PairForm (U 2) (U 0) Z)
    (xy : X*bar Y = -(Y*bar X)) (yz : Y*bar Z = -(Z*bar Y))
    (zx : Z*bar X = -(X*bar Z)) : exactTree U := by
  have h₀ := pull_conjugation (unit.1 0) (unit.1 1) hx
  have h₁ := pull_conjugation (unit.1 1) (unit.1 2) hy
  have h₂ := pull_conjugation (unit.1 2) (unit.1 0) hz
  have cycle := pull_cycle (A := U 0) (unit.1 1) (unit.1 2)
    (reverse_cycle hx.skew hy.skew hz.skew xy yz zx)
  obtain ⟨v,total,each⟩ := simultaneous_conjugations h₀ h₁ h₂ cycle
  apply one_way_tree v total (fun i => (each i).1)
  intro a
  obtain ⟨norm,x,y,z⟩ := each a
  exact all_pairs (v := fun j => U j * v a)
    (pulled_orthogonal (unit.1 0) (unit.1 1) hx norm x)
    (pulled_orthogonal (unit.1 1) (unit.1 2) hy norm y)
    (pulled_orthogonal (unit.1 2) (unit.1 0) hz norm z)

end
#print axioms one_way_of_forms
end LOCC.QuquartTree
