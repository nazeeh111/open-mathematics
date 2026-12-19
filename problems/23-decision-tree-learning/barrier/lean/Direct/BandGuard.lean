import Direct.BandTernary

/-! Restriction of a threshold to the exact remaining number of slots gives a disjoint product. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I J K : Type} [Field K] [DecidableEq I] [DecidableEq J]
  {U S : J → Finset I} {A : Finset J} {f : J → Map I K} {w k : ℕ}

theorem join_products (loc : ∀ j ∈ A, OnSet (f j) (U j))
    (sub : ∀ j ∈ A, S j ⊆ U j)
    (dis : ∀ j ∈ A, ∀ i ∈ A, j ≠ i → Disjoint (U j) (U i)) :
    OnSet (fun X => ∏ j ∈ A, f j X) (A.biUnion U) ∧
    cf (fun X => ∏ j ∈ A, f j X) (A.biUnion S) = ∏ j ∈ A, cf (f j) (S j) ∧
    (A.biUnion S).card = ∑ j ∈ A, (S j).card := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ _ => by simp,?_,by simp⟩
    simp [cf]
  | @insert i A hi ih =>
    have tail := subset_insert i A
    have mem := mem_insert_self i A
    obtain ⟨l,e,c⟩ := ih (fun j m => loc _ (tail m)) (fun j m => sub _ (tail m))
      (fun j m b p => dis j (tail m) b (tail p))
    have b : A.biUnion S ⊆ A.biUnion U := by
      intro x hx
      obtain ⟨j,hj,z⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨j,hj,sub _ (tail hj) z⟩
    have d : Disjoint (U i) (A.biUnion U) := by
      refine disjoint_left.mpr fun x a y => ?_
      obtain ⟨j,hj,z⟩ := mem_biUnion.mp y
      have ne : i ≠ j := fun eq => hi (eq.symm ▸ hj)
      exact disjoint_left.mp (dis i mem j (tail hj) ne) a z
    have add (F : J → Finset I) : (insert i A).biUnion F = F i ∪ A.biUnion F := by
      ext x
      simp only [mem_biUnion,mem_insert,mem_union]
      exact ⟨fun ⟨j,y,z⟩ => y.elim (fun a => Or.inl (a ▸ z)) (fun a => Or.inr ⟨j,a,z⟩),
        fun h => h.elim (fun a => ⟨i,Or.inl rfl,a⟩)
          fun ⟨j,y,z⟩ => ⟨j,Or.inr y,z⟩⟩
    simp only [add,prod_insert hi,sum_insert hi]
    refine ⟨?_,?_,?_⟩
    · intro X Y u
      exact congrArg₂ (fun a b : K => a*b)
        (loc _ mem X Y (fun j q => u _ (mem_union_left _ q)))
        (l X Y (fun j q => u _ (mem_union_right _ q)))
    · rw [pair_product (loc _ mem) l (sub _ mem) b d,e]
    rw [card_union_of_disjoint (d.mono (sub _ mem) b),c]

theorem product_large
    (live : ∀ j ∈ A, Live (f j) (U j) (S j))
    (dis : ∀ j ∈ A, ∀ i ∈ A, j ≠ i → Disjoint (U j) (U i))
    (pos : 0 < w) (size : ∀ j ∈ A, w ≤ (S j).card) :
    ¬ Below (A.card*w) (fun X => ∏ j ∈ A, f j X) := by
  obtain ⟨_,e,c⟩ := join_products (fun j hj => (live j hj).loc)
    (fun j hj => (live j hj).sub) dis
  have a : A.card*w ≤ (A.biUnion S).card := by
    rw [c]
    simpa using (sum_le_sum (s := A) size)
  intro low
  have h := low _ a
  rw [e] at h
  exact (prod_ne_zero_iff.mpr fun j hj =>
    (live j hj).good (card_pos.mp (pos.trans_le (size j hj)))) h

theorem block_product (t : ℕ) (m : J → ℕ) (blocks : ∀ j ∈ A, Block I K t (f j) (U j) (m j))
    (dis : ∀ j ∈ A, ∀ i ∈ A, j ≠ i → Disjoint (U j) (U i))
    (pos : 0 < w) (size : ∀ j ∈ A, 3^t*w ≤ 2^t*m j) :
    ¬ Below (A.card*w) (fun X => ∏ j ∈ A, f j X) := by
  have exists_wit (j : J) (h : j ∈ A) :
      ∃ S, Live (f j) (U j) S ∧ w ≤ S.card := by
    obtain ⟨S,l,z⟩ := (blocks j h).retains
    exact ⟨S,l,Nat.le_of_mul_le_mul_left ((size _ h).trans z) (by positivity)⟩
  choose! Y y s using exists_wit
  exact product_large y dis pos s

omit [DecidableEq J] [DecidableEq I] in
theorem threshold_to_product (u : ℕ) (H : J → Finset I → Bool)
    (a : A.card + u = k) (X : Finset I) :
    (if k ≤ (A.filter fun j => H j X).card + u then (1:K) else 0) =
      ∏ j ∈ A, if H j X then (1:K) else 0 := by
  by_cases b : ∀ j ∈ A, H j X = true
  · rw [filter_true_of_mem b]
    rw [if_pos a.ge]
    exact (prod_eq_one fun j hj => if_pos (b _ hj)).symm
  push_neg at b
  obtain ⟨i,hi,z⟩ := b
  have lt : (A.filter fun j => H j X).card < A.card := by
    apply card_lt_card
    exact ⟨filter_subset _ _,fun bad => z (mem_filter.mp (bad hi)).2⟩
  rw [if_neg (by omega)]
  exact (prod_eq_zero hi (if_neg z)).symm

end Direct.Band
