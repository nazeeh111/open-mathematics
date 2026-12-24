import CoordinateWeight
import CriticalFrames

/-! Reindexing the two levels of the incidence summation. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}
variable {H : Sites n} {u v : Vec m}


section Place
variable {α β : Type*} [DecidableEq β] {s : Finset α} {z : Finset β} {f : α → β}

def place (s : Finset α) (f : α → β) (g : α → ℝ) (j : β) : ℝ :=
  ∑ i ∈ s, if f i = j then g i else 0

theorem place_apply (hf : Set.InjOn f ↑s) (g : α → ℝ) {i : α} (hi : i ∈ s) :
    place s f g (f i) = g i := by
  unfold place
  rw [sum_eq_single_of_mem i hi,if_pos rfl]
  intro j hj hne
  exact if_neg (fun eq => hne (hf hj hi eq))

theorem place_sum (hf : Set.InjOn f ↑s) (hz : ∀ i ∈ s, f i ∈ z)
    (g : α → ℝ) (F : β → ℝ → ℝ) (hF : ∀ j, F j 0 = 0) :
    ∑ j ∈ z, F j (place s f g j) = ∑ i ∈ s, F (f i) (g i) := by
  have hex : s.image f ⊆ z := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hz _ hi
  have he : (∑ j ∈ s.image f, F j (place s f g j)) =
      ∑ j ∈ z, F j (place s f g j) := by
    apply sum_subset hex
    intro j _ hn
    have h : place s f g j = 0 := sum_eq_zero fun i hi =>
      if_neg (fun e => hn (mem_image.mpr ⟨i,hi,e⟩))
    rw [h,hF]
  rw [← he,sum_image hf]
  apply sum_congr rfl
  intro i hi
  rw [place_apply hf g hi]

end Place

def column (a : ArrayR n m) (H J : Sites n) :=
  place J (fun i => J.erase i) (weight a J) H

theorem erase_inj (J : Sites n) : Set.InjOn (fun i => J.erase i) ↑J := by
  intro i hi j hj he
  change i ∈ J at hi
  change J.erase i = J.erase j at he
  by_contra hn
  have h : i ∈ J.erase j := mem_erase.mpr ⟨hn,hi⟩
  rw [← he] at h
  exact not_mem_erase _ _ h

theorem column_add (a : ArrayR n m) (hi : i ∉ H) :
    column a H (insert i H) = weight a (insert i H) i := by
  have e := place_apply (erase_inj (insert i H)) (weight a (insert i H)) (mem_insert_self i H)
  rw [erase_insert hi] at e
  exact e

theorem column_sq (a : ArrayR n m) {k : ℕ} {J : Sites n} (hJ : J.card = k+1) :
    (∑ H ∈ level n k, column a H J ^ 2) = ∑ i ∈ J, weight a J i ^ 2 := by
  refine place_sum (erase_inj J) ?_ (weight a J) (fun _ x => x^2) (by simp)
  intro i hi
  rw [in_level,card_erase_of_mem hi,hJ]; omega

theorem insert_inj (a : ArrayR n m) (H : Sites n) (u v : Vec m) :
    Set.InjOn (fun i => insert i H) ↑(windowSet a H u v 1) := by
  intro i hi j hj he
  change insert i H = insert j H at he
  have h : i ∈ insert j H := by rw [← he]; exact mem_insert_self i H
  exact (mem_insert.mp h).resolve_right (window_ok hi).1

end CriticalFrames.Geometry
end
