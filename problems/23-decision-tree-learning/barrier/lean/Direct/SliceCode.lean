import Direct.SliceMerge

/-! All lists can use the same finite family of codes. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {X : Type} [DecidableEq X] [Fintype X] {d a M b : ℕ}
    {r : X → Fin d} {L : Fin d → Finset (Finset X)} {W : Finset X} {p : X → ℕ}
    {I : Finset (Fin d)} {Y : Fin d → Finset X}

abbrev Word (L : Fin d → Finset (Finset X)) :=
  (j : Fin d) → ↥(insert (univ : Finset X) (L j))

def chosen (t : Word L) := univ.filter fun j => (t j).val ∈ L j
def merge (t : Word L) := combine (chosen t) (fun j => (t j).val)

def listing (L : Fin d → Finset (Finset X)) (a : ℕ) :=
  (univ.filter fun t : Word L => a < (chosen t).card).image merge

theorem bounded_listing (h : ∀ i, (L i).card ≤ b) :
    (listing L a).card ≤ (b+1)^d := by
  refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
  rw [card_univ]
  unfold Word
  rw [Fintype.card_pi]
  have e : ∀ j, Fintype.card ↥(insert (univ : Finset X) (L j)) ≤ b+1 := by
    intro j
    rw [Fintype.card_coe]
    exact (card_insert_le ..).trans (Nat.add_le_add_right (h j) 1)
  exact (prod_le_prod' (fun i _ => e i)).trans_eq
    (by simp)

theorem listed (h : a < I.card)
    (e : ∀ j ∈ I, ∃ w ∈ L j, W ∩ cut r j ⊆ w) :
    ∃ y ∈ listing L a, W ⊆ y := by
  have ext : ∀ j, ∃ w : ↥(insert (univ : Finset X) (L j)),
      W ∩ cut r j ⊆ w.val ∧ (j ∈ I → w.val ∈ L j) := by
    intro j
    by_cases m : j ∈ I
    · obtain ⟨w,n,u⟩ := e j m
      exact ⟨⟨w,mem_insert_of_mem n⟩, u, fun _ => n⟩
    · exact ⟨⟨univ,mem_insert_self ..⟩,subset_univ _,fun p => False.elim (m p)⟩
  choose f t using ext
  let s : Word L := f
  have sub : I ⊆ chosen s :=
    fun j hj => mem_filter.mpr ⟨mem_univ _,(t j).2 hj⟩
  exact ⟨merge s, mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,
    h.trans_le (card_le_card sub)⟩,rfl⟩,combine_extends (r := r) (fun j _ => (t j).1)⟩

theorem listed_safe (e : W ∈ listing L a) {P : Finset X} (h : P.card ≤ a)
    (g : ∀ j, ∀ y ∈ L j, ¬P ⊆ y) :
    ¬P ⊆ W := by
  obtain ⟨t,m,rfl⟩ := mem_image.mp e
  exact combine_avoids h (mem_filter.mp m).2
    (fun j hj => g j _ (mem_filter.mp hj).2)

theorem listed_cost (e : W ∈ listing L a) (on : ∀ x, 1 ≤ p x) (pos : 1 ≤ M)
    (g : ∀ j, ∀ y ∈ L j, (∏ x ∈ cut r j \ y, p x) ≤ M) :
    (∏ x ∈ Wᶜ, p x) ≤ M^d := by
  obtain ⟨t,m,rfl⟩ := mem_image.mp e
  exact combine_price on pos (r := r) (fun j hj => g j _ (mem_filter.mp hj).2)

end Direct.Slice
