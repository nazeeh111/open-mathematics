import Direct.WeakJoint

/-! Packing, report counts and distinct surviving tag witnesses. -/

open Finset Direct.Coding
open scoped Classical
noncomputable section
namespace Direct.Weak
set_option maxHeartbeats 1900000

variable {A J V : Type}

/-- A maximal disjoint collection accounts for all the missed tests. -/
theorem pack_domains (bad : Finset J) (D : J → Finset A) (L d : ℕ)
    (h : ∀ j ∈ bad, (bad.filter fun i => ¬ Disjoint (D j) (D i)).card ≤ d)
    (ne : ∀ j ∈ bad, (D j).Nonempty) :
    bad.card ≤ L*d ∨
      ∃ S ⊆ bad, L ≤ S.card ∧ (S : Set J).PairwiseDisjoint D := by
  let ok := bad.powerset.filter fun (S : Finset J) => (S : Set J).PairwiseDisjoint D
  have h0 : ok.Nonempty := by
    refine ⟨∅,?_⟩
    simp [ok]
  obtain ⟨S,hok,hm⟩ := exists_max_image ok Finset.card h0
  obtain ⟨hsub,hs⟩ := mem_filter.mp hok
  have sub := mem_powerset.mp hsub
  by_cases big : L ≤ S.card
  · exact Or.inr ⟨S,sub,big,hs⟩
  left
  let nei := fun j => bad.filter fun i => ¬ Disjoint (D j) (D i)
  have cover : bad ⊆ S.biUnion nei := by
    intro i hi
    rw [mem_biUnion]
    by_contra missing
    have dis : ∀ j ∈ S, Disjoint (D i) (D j) := by
      intro j hj
      by_contra hh
      exact missing ⟨j,hj,mem_filter.mpr ⟨hi,fun t => hh t.symm⟩⟩
    have out : i ∉ S := by
      intro present
      obtain ⟨x,hx⟩ := ne i hi
      exact Finset.disjoint_left.mp (dis i present) hx hx
    have bigger : insert i S ∈ ok := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hi sub),?_⟩
      intro u hu v hv huv
      rcases mem_insert.mp hu with rfl|su <;>
        rcases mem_insert.mp hv with rfl|sv
      · exact (huv rfl).elim
      · exact dis _ sv
      · exact (dis _ su).symm
      exact hs su sv huv
    have k := hm (insert i S) bigger
    rw [card_insert_of_not_mem out] at k
    omega
  calc
    bad.card ≤ (S.biUnion nei).card := card_le_card cover
    _ ≤ ∑ j ∈ S, (nei j).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, d := sum_le_sum (fun j hj => h j (sub hj))
    _ = S.card*d := by simp
    _ ≤ L*d := Nat.mul_le_mul_right _ (by omega)

/-- Each retained test uses a disjoint share of the passing reports. -/
theorem report_budget [Fintype J] [DecidableEq J] (W : Finset A) (r : A → J) (b : ℕ) :
    b * (univ.filter fun i => b < 4 * (W.filter fun a => r a = i).card).card ≤
      4*W.card := by
  let S := univ.filter fun i => b < 4 * (W.filter fun a => r a = i).card
  let c := fun i => (W.filter fun a => r a = i).card
  have total : ∑ i, c i = W.card := by
    have t := sum_fiberwise W r (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at t
    exact t
  calc
    b*S.card = ∑ _ ∈ S, b := by simp [mul_comm]
    _ ≤ ∑ i ∈ S, 4 * c i :=
      sum_le_sum (fun _ h => le_of_lt (mem_filter.mp h).2)
    _ ≤ ∑ i, 4 * c i := sum_le_sum_of_subset (subset_univ _)
    _ = 4*W.card := by rw [← mul_sum,total]

/-- The union survives even if another satisfied pattern uses the same tag. -/
theorem survives [DecidableEq V] (used : Finset J) (lit : J → Finset V)
    (marked : Finset V) (owner : J → V) (allTags : Finset V)
    (hm : ∀ j ∈ used, Disjoint (lit j) marked)
    (he : ∀ j ∈ used, owner j ∈ lit j)
    (hu : ∀ j ∈ used, lit j ⊆ allTags)
    (hd : (used : Set J).PairwiseDisjoint lit) :
    used.card ≤ (allTags \ marked).card := by
  have f : Set.InjOn owner used := by
    intro i hi j hj hij
    by_contra h
    have a := he i hi
    rw [hij] at a
    exact Finset.disjoint_left.mp (hd hi hj h) a (he j hj)
  rw [← card_image_of_injOn f]
  apply card_le_card
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact mem_sdiff.mpr ⟨hu j hj (he j hj), Finset.disjoint_left.mp (hm j hj) (he j hj)⟩

end Direct.Weak
