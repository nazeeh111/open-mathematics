import Direct.PoolFill

/-! Every fiber has the same size, including over the binary field. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Storage
set_option maxHeartbeats 1900000

variable {I J G : Type} [DecidableEq I] [DecidableEq J] [AddCommGroup G]
  {d N : ℕ} {L A : Finset J} {R : J → Finset I} {Z S : Finset I}

def agrees (A : Finset J) (R : J → Finset I) (b : J → G) (x : I → G) :=
  ∀ j ∈ A, ∑ i ∈ R j, x i = b j

/-- Translating by a word with the desired difference is a bijection
between the two output fibers. -/
def shift (b c : J → G) (z : I → G) (eq : agrees A R (c-b) z) :
    {x : I → G // agrees A R b x} ≃ {x : I → G // agrees A R c x} where
  toFun x := ⟨x.val + z,by
    intro j hj
    simp only [Pi.add_apply,sum_add_distrib,x.property j hj,eq j hj,Pi.sub_apply]
    exact add_sub_cancel _ _⟩
  invFun y := ⟨y.val - z,by
    intro j hj
    simp only [Pi.sub_apply,sum_sub_distrib,y.property j hj,eq j hj]
    exact sub_sub_cancel _ _⟩
  left_inv _ := Subtype.ext (add_sub_cancel_right _ _)
  right_inv _ := Subtype.ext (sub_add_cancel _ _)

theorem equal_fibers [Fintype I] [Fintype G] (layout : Layout d N R L)
    (sub : A ⊆ L) (many : A.card ≤ N) (b c : J → G) :
    (univ.filter (agrees A R b)).card = (univ.filter (agrees A R c)).card := by
  have cheap : ∀ j ∈ A, 4*(R j ∩ ∅).card < d := by simp [layout.pos]
  obtain ⟨z,_,eq⟩ := fill layout sub many cheap (0 : I → G) (c-b)
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (shift b c z eq)

end Direct.Storage
