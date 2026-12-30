import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two signed differences determine the deleted and added
address positions. Distinct transitions force many distinct colors. -/
namespace CubeTree.Colour
open Finset

theorem difference {x y a b : ℤ} (ne : x ≠ y)
    (fst : y-x = b-a) (snd : y^2-x^2 = b^2-a^2) :
    x=a ∧ y=b := by
  have d : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have product : (y-x)*(y+x) = (y-x)*(b+a) := by
    calc
      _ = y^2-x^2 := by ring
      _ = b^2-a^2 := snd
      _ = (b-a)*(b+a) := by ring
      _ = _ := by rw [fst]
  have e := mul_left_cancel₀ d product
  omega

theorem lift {x y n : ℤ} (hn : 0 < n) (a : -n < 2*x) (b : 2*x < n)
    (c : -n < 2*y) (d : 2*y < n) (modulo : n ∣ x-y) :
    x=y := by
  obtain ⟨k,h⟩ := modulo
  by_cases hz : k = 0
  · rw [hz,mul_zero] at h
    omega
  rcases lt_or_gt_of_ne hz with neg | pos
  · have z := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hn.le
    nlinarith
  · have z := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hn.le
    nlinarith

theorem fromResidues {x y a b n m : ℤ} (ne : x ≠ y) (pn : 0 < n) (pm : 0 < m)
    (first : n ∣ (y-x)-(b-a)) (second : m ∣ (y^2-x^2)-(b^2-a^2))
    (ab : -n < 2*(y-x) ∧ 2*(y-x) < n)
    (cd : -n < 2*(b-a) ∧ 2*(b-a) < n)
    (ef : -m < 2*(y^2-x^2) ∧ 2*(y^2-x^2) < m)
    (gh : -m < 2*(b^2-a^2) ∧ 2*(b^2-a^2) < m) :
    x=a ∧ y=b :=
  difference ne (lift pn ab.1 ab.2 cd.1 cd.2 first) (lift pm ef.1 ef.2 gh.1 gh.2 second)

theorem many {I C : Type} (edges : Finset I) (vertices : Finset C)
    (start finish : I → C) (inside : ∀ i ∈ edges, start i ∈ vertices ∧ finish i ∈ vertices)
    (different : ∀ i ∈ edges, ∀ j ∈ edges, start i = start j → finish i = finish j → i = j) :
    edges.card ≤ vertices.card^2 := by
  classical
  let f := fun i => (start i,finish i)
  have h : Set.InjOn f (↑edges : Set I) := by
    intro i hi j hj eq
    exact different i hi j hj (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have incl : edges.image f ⊆ vertices ×ˢ vertices := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr (inside i hi)
  rw [← card_image_of_injOn h, pow_two, ← card_product]
  exact card_le_card incl

end CubeTree.Colour
