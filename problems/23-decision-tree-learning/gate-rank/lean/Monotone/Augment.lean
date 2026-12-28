import Monotone.Slot
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Push

/-! An exchange failure gives a three-variable obstruction. We work
    directly with the down-set so that the argument applies to an
    oracle that does not satisfy the matroid promise. -/
namespace CubeTree.Augment
open Finset
variable {I : Type} [DecidableEq I]

def Down (ind : Finset I → Prop) : Prop :=
  ∀ ⦃A B⦄, A ⊆ B → ind B → ind A

def Stuck (ind : Finset I → Prop) (A B : Finset I) : Prop :=
  ∀ i ∈ B \ A, ¬ind (insert i A)

def Triple (ind : Finset I → Prop) : Prop :=
  ∃ (C : Finset I) (x y z : I), x ∉ C ∧ y ∉ C ∧ z ∉ C ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ind (insert x C) ∧ ind (insert z (insert y C)) ∧
    ¬ind (insert y (insert x C)) ∧ ¬ind (insert z (insert x C))

/-- Move closer to B, or add two elements of B after removing one element. -/
theorem obstruction {ind : Finset I → Prop} (down : Down ind)
    (A B : Finset I) (a : ind A) (b : ind B) (lt : A.card < B.card)
    (no : Stuck ind A B) : Triple ind := by
  classical
  suffices step : ∀ n : ℕ, ∀ D : Finset I, (D \ B).card ≤ n → ind D →
      D.card < B.card → Stuck ind D B → Triple ind by
    exact step _ A le_rfl a lt no
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D d ok small stuck
    by_cases sub : D ⊆ B
    · obtain ⟨i, hi⟩ := Finset.not_subset.mp (show ¬ B ⊆ D from fun h => Nat.not_le.mpr small (card_le_card h))
      exact False.elim (stuck i (mem_sdiff.mpr hi) (down (insert_subset hi.1 sub) b))
    obtain ⟨x,xd,xb⟩ := Finset.not_subset.mp sub
    let C := D.erase x
    have cx : x ∉ C := by simp [C]
    have cd : C ⊆ D := erase_subset _ _
    have back : insert x C = D := insert_erase xd
    have less : (C \ B).card < n := by
      apply lt_of_lt_of_le _ d
      apply card_lt_card
      constructor
      · intro j hj
        exact mem_sdiff.mpr ⟨cd (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩
      · intro inc
        exact cx (mem_sdiff.mp (inc (mem_sdiff.mpr ⟨xd,xb⟩))).1
    have size : C.card+1 = D.card := by
      rw [← card_insert_of_not_mem cx,back]
    have okc := down cd ok
    by_cases short : Stuck ind C B
    · exact ih _ less C le_rfl okc (by omega) short
    unfold Stuck at short
    push_neg at short
    obtain ⟨y,hy,iy⟩ := short
    obtain ⟨yb,yc⟩ := mem_sdiff.mp hy
    have xy : x ≠ y := by rintro rfl; exact xb yb
    have yd : y ∉ D := by rw [← back]; simp [Ne.symm xy,yc]
    have next : insert y C \ B = C \ B := by
      ext j
      by_cases h : j = y
      · subst j; simp [yb]
      simp [h]
    have remain : (insert y C \ B).card < n := by rwa [next]
    by_cases stop : Stuck ind (insert y C) B
    · exact ih _ remain _ le_rfl iy (by rw [card_insert_of_not_mem yc]; omega) stop
    unfold Stuck at stop
    push_neg at stop
    obtain ⟨z,hz,iz⟩ := stop
    obtain ⟨zb,zn⟩ := mem_sdiff.mp hz
    have xz : x ≠ z := by rintro rfl; exact xb zb
    have yz : y ≠ z := fun e => zn (mem_insert.mpr (Or.inl e.symm))
    have zc : z ∉ C := fun h => zn (mem_insert.mpr (Or.inr h))
    have zd : z ∉ D := by rw [← back]; simp [Ne.symm xz,zc]
    refine ⟨C,x,y,z,cx,yc,zc,xy,xz,yz,?_,iz,?_,?_⟩
    · rwa [back]
    · rw [back]; exact stuck _ (mem_sdiff.mpr ⟨yb,yd⟩)
    · rw [back]; exact stuck _ (mem_sdiff.mpr ⟨zb,zd⟩)

theorem four_corners {ind : Finset I → Prop} (down : Down ind)
    (C : Finset I) (x y z : I) (xok : ind (insert x C))
    (yzok : ind (insert z (insert y C)))
    (xy : ¬ind (insert y (insert x C))) :
    ind C ∧ ind (insert y C) ∧ ind (insert z C) ∧
      ¬ind (insert z (insert y (insert x C))) := by
  refine ⟨down (subset_insert _ _) xok, down (subset_insert _ _) yzok,?_,?_⟩
  · exact down (insert_subset (mem_insert_self _ _)
      ((subset_insert _ _).trans (subset_insert _ _))) yzok
  · exact fun h => xy (down (subset_insert _ _) h)

/-- Every trace on the difference of two bases can be extended, using
    the second base as the source of the extra positions. -/
theorem distance {F : Finset (Finset I)} (A B : Finset I)
    (complete : ∀ T ∈ (A \ B).powerset, ∃ X ∈ F, X ∩ (A \ B) = T) :
    2 ^ (A \ B).card ≤ F.card := by
  classical
  let hits := F.image (fun X => X ∩ (A \ B))
  have cover : (A \ B).powerset ⊆ hits := by
    intro T h
    obtain ⟨X,hX,e⟩ := complete T h
    exact mem_image.mpr ⟨X,hX,e⟩
  rw [← card_powerset]
  exact (card_le_card cover).trans card_image_le

end CubeTree.Augment
