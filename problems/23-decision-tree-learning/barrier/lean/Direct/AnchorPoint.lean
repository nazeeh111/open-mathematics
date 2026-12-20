import Direct.AnchorTail

/-! Exact probability of a specified number of counted positions. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I : Type} [DecidableEq I] [Fintype I]

def point (S : Finset I) (a b : Input I) (d : ℕ) (w : sample I) :=
  (marks S a w.1).card = d ∧ Agrees (S \ marks S a w.1) w.2 b

def level (l d : ℕ) : ℚ := ((l.choose d : ℚ) * 2^d) / 4^l

theorem point_size (S : Finset I) (a b : Input I) (d : ℕ) :
    (pairSet (point S a b d)).card * 4^S.card =
      (trials I)^2 * (S.card.choose d * 2^d) := by
  let X := pairSet (point S a b d)
  have part : ∀ w ∈ X, marks S a w.1 ∈ powersetCard d S := by
    intro w hw
    exact mem_powersetCard.mpr ⟨filter_subset _ _, (mem_filter.mp hw).2.1⟩
  have pieces := sum_fiberwise_of_maps_to part (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at pieces
  change X.card * _ = _
  rw [← pieces,sum_mul]
  calc
    _ = ∑ _L ∈ powersetCard d S, (trials I)^2 * 2^d := by
      refine sum_congr rfl ?_
      intro L hL
      obtain ⟨sub,eq⟩ := mem_powersetCard.mp hL
      have c : X.filter (fun w => marks S a w.1 = L) = slice S L a b := by
        ext w
        by_cases he : marks S a w.1 = L <;>
          simp [X,pairSet,point,slice,box,← fiber sub,he,eq]
      rw [c,slice_size sub,eq]
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_powersetCard];ring

theorem point_mass (S : Finset I) (a b : Input I) (d : ℕ) :
    ratMass (point S a b d) = level S.card d := by
  have pos : 0 < trials I := Fintype.card_pos
  unfold ratMass level
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm ((S.card.choose d : ℚ) * 2^d)]
  exact_mod_cast point_size S a b d

theorem mass_le {P Q : sample I → Prop} (pq : ∀ w, P w → Q w) :
    ratMass P ≤ ratMass Q := by
  have sub : pairSet P ⊆ pairSet Q := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,pq w (mem_filter.mp hw).2⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub)
    (sq_nonneg (trials I : ℚ))

end Direct.Anchor
