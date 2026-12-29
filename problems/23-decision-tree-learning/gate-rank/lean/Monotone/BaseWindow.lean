import Monotone.Augment

/-! Preserve all unpinned relevant positions at once. A base here is
    recorded by an independent set of maximum size r. -/
namespace CubeTree.Augment
open Finset
variable {I : Type} [DecidableEq I]

def Exchange (ind : Finset I → Prop) : Prop :=
  ∀ ⦃A B⦄, ind A → ind B → A.card < B.card →
    ∃ i ∈ B \ A, ind (insert i A)

theorem grow {ind : Finset I → Prop} (exchange : Exchange ind) {A B : Finset I}
    (a : ind A) (b : ind B) (le : A.card ≤ B.card) :
    ∃ C, A ⊆ C ∧ C ⊆ A ∪ B ∧ ind C ∧ C.card = B.card := by
  classical
  suffices go : ∀ n : ℕ, ∀ D : Finset I, D ⊆ A ∪ B → A ⊆ D → ind D →
      D.card ≤ B.card → B.card ≤ D.card + n →
      ∃ C, A ⊆ C ∧ C ⊆ A ∪ B ∧ ind C ∧ C.card = B.card by
    exact go B.card A subset_union_left Subset.rfl a le (by omega)
  intro n
  induction n with
  | zero =>
    intro D sub inc ok h v
    exact ⟨D,inc,sub,ok,by omega⟩
  | succ n ih =>
    intro D sub inc ok h v
    by_cases e : D.card = B.card
    · exact ⟨D,inc,sub,ok,e⟩
    obtain ⟨i,hi,new⟩ := exchange ok b (by omega)
    obtain ⟨ib,ne⟩ := mem_sdiff.mp hi
    apply ih (insert i D) (insert_subset (mem_union.mpr (Or.inr ib)) sub)
      (inc.trans (subset_insert _ _)) new
    · rw [card_insert_of_not_mem ne]; omega
    · rw [card_insert_of_not_mem ne]; omega

def NoColoop (ind : Finset I → Prop) (E : Finset I) (r : ℕ) :=
  ∀ i ∈ E, ∃ B ⊆ E, i ∉ B ∧ ind B ∧ B.card = r

/-- If X is maximal on C then the restriction to the other elements
    still has no coloops. The same X works for every unpinned element. -/
theorem all_survive {ind : Finset I → Prop} (down : Down ind) (ex : Exchange ind)
    {E C X : Finset I} {r : ℕ} (live : NoColoop ind E r) (ok : ind X)
    (fits : X.card ≤ r)
    (maximal : ∀ i ∈ C \ X, ¬ind (insert i X)) :
    NoColoop (fun Z => ind (X ∪ Z)) (E \ C) (r-X.card) := by
  intro j hj
  obtain ⟨je,_⟩ := mem_sdiff.mp hj
  obtain ⟨B,be,bj,good,size⟩ := live j je
  obtain ⟨D,xd,sub,yes,eq⟩ := grow ex ok good (by omega)
  have part : D \ X ⊆ E \ C := by
    intro i hi
    obtain ⟨id,ix⟩ := mem_sdiff.mp hi
    have ib : i ∈ B := (mem_union.mp (sub id)).resolve_left ix
    refine mem_sdiff.mpr ⟨be ib,fun ic => ?_⟩
    exact maximal i (mem_sdiff.mpr ⟨ic,ix⟩) (down (insert_subset id xd) yes)
  refine ⟨D \ X,part,?_,?_,?_⟩
  · intro h
    obtain ⟨jd,jx⟩ := mem_sdiff.mp h
    exact bj ((mem_union.mp (sub jd)).resolve_left jx)
  · have lift : X ∪ (D \ X) = D := by
      ext i
      simp only [mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (@xd i) And.left, fun h => by
        by_cases m : i ∈ X
        · exact Or.inl m
        · exact Or.inr ⟨h,m⟩⟩
    change ind (X ∪ (D \ X))
    rwa [lift]
  · rw [card_sdiff xd,eq,size]

/-- The 2^d choices really yield distinct bases inside the two-base window. -/
theorem many_bases {ind : Finset I → Prop} (down : Down ind) (ex : Exchange ind)
    {A B : Finset I} (a : ind A) (b : ind B) (eq : A.card = B.card)
    {F : Finset (Finset I)} (allB : ∀ X, A ∩ B ⊆ X → X ⊆ A ∪ B →
      ind X → X.card = B.card → X ∈ F) :
    2^(A \ B).card ≤ F.card := by
  apply distance A B
  intro T ht
  have sub := mem_powerset.mp ht
  have small : A ∩ B ∪ T ⊆ A := by
    intro i h
    rcases mem_union.mp h with hab|ti
    · exact (mem_inter.mp hab).1
    · exact (mem_sdiff.mp (sub ti)).1
  obtain ⟨X,l,h,good,e⟩ := grow ex (down small a) b ((card_le_card small).trans eq.le)
  refine ⟨X,allB X (subset_union_left.trans l)
    (h.trans (union_subset_union small Subset.rfl)) good e,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨ix,id⟩ := mem_inter.mp hi
    have ib := (mem_sdiff.mp id).2
    exact (mem_union.mp ((mem_union.mp (h ix)).resolve_right ib)).resolve_left
      (fun z => ib (mem_inter.mp z).2)
  · intro hi
    exact mem_inter.mpr ⟨l (mem_union.mpr (Or.inr hi)),sub hi⟩

end CubeTree.Augment
