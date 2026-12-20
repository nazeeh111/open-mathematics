import QuquartTree
namespace LOCC.QuquartTree
open Matrix
noncomputable section

def bar {m n : Type} (A : Matrix m n ℂ) : Matrix m n ℂ := Aᴴᵀ

theorem bar_mul {m n p : Type} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    bar (A*B) = bar A * bar B := by rw [bar,conjTranspose_mul,transpose_mul]; rfl

theorem bar_unit {m : Type} [Fintype m] [DecidableEq m] :
    bar (1 : Matrix m m ℂ) = 1 := by simp [bar]

theorem bar_adjoint {m n : Type} (X : Matrix m n ℂ) : (bar X)ᴴ = bar Xᴴ := rfl

theorem bar_transpose {m n : Type} (X : Matrix m n ℂ) : (bar X)ᵀ = Xᴴ := rfl

theorem bar_scale {m n : Type} (c : ℂ) (A : Matrix m n ℂ) :
    bar (c • A) = star c • bar A := by rw [bar,conjTranspose_smul,transpose_smul]; rfl

theorem bar_bar {m n : Type} (X : Matrix m n ℂ) : bar (bar X) = X := by
  apply Matrix.ext
  intro i j
  simp [bar]

theorem bar_add {m n : Type} (X Y : Matrix m n ℂ) : bar (X+Y) = bar X + bar Y := by
  simp [bar]

theorem bar_sub {m n : Type} (X Y : Matrix m n ℂ) : bar (X-Y) = bar X - bar Y := by
  simp [bar]

theorem bar_zero {m n : Type} : bar (0 : Matrix m n ℂ) = 0 := by simp [bar]

theorem bar_of_transpose {m n : Type} (X : Matrix m n ℂ) : bar Xᵀ = Xᴴ := rfl

end
end LOCC.QuquartTree
