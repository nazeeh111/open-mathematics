import PhysicalTree
namespace LOCC.QuquartTree
open Matrix
theorem all_pairs {v : Label → Column}
    (h₁ : (v 0)ᴴ * v 1 = 0) (h₂ : (v 1)ᴴ * v 2 = 0)
    (h₃ : (v 2)ᴴ * v 0 = 0) :
    ∀ i j, i ≠ j → (v i)ᴴ * v j = 0 := by
  have reverse (i j : Label) (h : (v i)ᴴ * v j = 0) : (v j)ᴴ * v i = 0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg Matrix.conjTranspose h
  have all : ∀ i : Label, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  intro i j bad
  rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl
  · exact (bad rfl).elim
  · exact h₁
  · exact reverse 2 0 h₃
  · exact reverse 0 1 h₁
  · exact (bad rfl).elim
  · exact h₂
  · exact h₃
  · exact reverse 1 2 h₂
  · exact (bad rfl).elim

end LOCC.QuquartTree
