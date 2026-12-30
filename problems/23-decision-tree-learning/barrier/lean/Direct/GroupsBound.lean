import Direct.GroupsReject
import Direct.GroupsLow

/-! A family of minimal nonmembers of quadratic dimension. -/
open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {I : Type}

def MinimalFailure (r : ℕ) (f : Finset I → Prop) : Prop :=
  Monotone f ∧ ¬Product r f ∧ ∀ i b, Product r (pin f i b)

theorem rectangle (a b : ℕ) :
    let V := Cell (Fin (a+1)) (Fin (b+2))
    Fintype.card V = (a+2)*(b+2) ∧
      MinimalFailure (a+b+2) (rule (R := Fin (a+1)) (J := Fin (b+2))) := by
  refine ⟨?_, rule_increasing, ?_, ?_⟩
  · simp [Cell, Fintype.card_option]
  · apply rule_not_product (0 : Fin (a+1)) (0 : Fin (b+2)) (⟨1,by omega⟩ : Fin (b+2))
    · intro q
      have : 0 = (1 : ℕ) := congrArg Fin.val q
      omega
    · simp only [Fintype.card_fin]
      omega
  · intro p bit
    cases bit
    · rcases p with ⟨_|i,j⟩
      · apply core_low
        simp only [Fintype.card_fin]
        omega
      · apply row_low
        · omega
        · simp only [Fintype.card_fin]
          omega
    · apply any_high
      simp only [Fintype.card_fin]
      omega

theorem lower {r : ℕ} (size : 2 ≤ r) :
    ∃ (I : Type) (_ : Fintype I) (f : Finset I → Prop),
      Fintype.card I = ((r+2)/2)*((r+3)/2) ∧ MinimalFailure r f := by
  let a := (r+2)/2 - 2
  let b := (r+3)/2 - 2
  obtain ⟨card, fail⟩ := rectangle a b
  refine ⟨Cell (Fin (a+1)) (Fin (b+2)), inferInstance, rule, ?_, ?_⟩
  · rw [card]
    have h : a + 2 = (r + 2)/2 := by dsimp [a]; omega
    have k : b + 2 = (r + 3)/2 := by dsimp [b]; omega
    rw [h,k]
  · have j : a+b+2 = r := by dsimp [a,b]; omega
    rwa [j] at fail

end Direct.Groups
