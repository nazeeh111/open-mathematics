import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
An injective increasing map on all ideals between two finite posets
of the same size is induced by a bijection of their elements. This
does not assume preservation of meets, joins or incomparabilities.
-/
namespace IrvingLeather.Maximal
open Finset
noncomputable section
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y] [PartialOrder X] [PartialOrder Y]
set_option maxHeartbeats 800000

def Lower (S : Finset X) := ∀ ⦃b⦄, b ∈ S → ∀ ⦃a⦄, a ≤ b → a ∈ S

def strict (x : X) := univ.filter fun y => y < x

@[simp] lemma mem_strict (x y : X) : y ∈ strict x ↔ y < x := by simp [strict]

theorem strict_lower (x : X) : Lower (strict x) :=
  fun _ hb _ h => (mem_strict _ _).mpr (lt_of_le_of_lt h ((mem_strict _ _).mp hb))

theorem add_lower {S : Finset X} {x : X} (h : Lower S) (a : strict x ⊆ S) :
    Lower (insert x S) := by
  intro i hi j ji
  rcases mem_insert.mp hi with rfl | hi
  · exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
      a ((mem_strict _ _).mpr (lt_of_le_of_ne ji ne)))
  · exact mem_insert_of_mem (h hi ji)

lemma remove_last {S T : Finset X} (h : Lower T) (hs : Lower S) (sub : S ⊂ T) :
    ∃ x ∈ T, S ⊆ T.erase x ∧ Lower (T.erase x) := by
  obtain ⟨x,hx,best⟩ := (T \ S).exists_max_image (fun y => (strict y).card) (by
    by_contra e
    apply sub.2
    intro i hi
    by_contra f
    exact e ⟨i,mem_sdiff.mpr ⟨hi,f⟩⟩)
  obtain ⟨inT,out⟩ := mem_sdiff.mp hx
  refine ⟨x,inT,fun i hi => mem_erase.mpr ⟨?_,sub.1 hi⟩,?_⟩
  · intro e
    exact out (e ▸ hi)
  · intro y hy z zy
    obtain ⟨ne,yt⟩ := mem_erase.mp hy
    refine mem_erase.mpr ⟨?_,h yt zy⟩
    rintro rfl
    have lt := lt_of_le_of_ne zy (Ne.symm ne)
    have a : strict z ⊂ strict y := by
      refine ⟨fun i hi => (mem_strict _ _).mpr (lt_trans ((mem_strict _ _).mp hi) lt),?_⟩
      intro e
      exact (lt_irrefl z) ((mem_strict _ _).mp (e ((mem_strict _ _).mpr lt)))
    exact (not_lt_of_ge (best y (mem_sdiff.mpr ⟨yt,fun hy' => out (hs hy' zy)⟩)))
      (card_lt_card a)

structure MapOfIdeals (X Y : Type) [PartialOrder X] [PartialOrder Y] where
  f : Finset X → Finset Y
  lower : ∀ S, Lower S → Lower (f S)
  mono : ∀ ⦃S T⦄, Lower S → Lower T → S ⊆ T → f S ⊆ f T
  inj : ∀ ⦃S T⦄, Lower S → Lower T → f S = f T → S = T

namespace MapOfIdeals
variable (F : MapOfIdeals X Y)

omit [Fintype Y] in
theorem growth {S T : Finset X} (hs : Lower S) (ht : Lower T) (sub : S ⊆ T) :
    (F.f S).card + T.card ≤ (F.f T).card + S.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases eq : S = T
    · subst T
      exact le_rfl
    obtain ⟨x,hx,inc,low⟩ := remove_last ht hs (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    have de := erase_ssubset hx
    have a := ih (T.erase x) de low inc
    have b : F.f (T.erase x) ⊂ F.f T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨F.mono low ht de.1,?_⟩
      intro e
      exact (Finset.ssubset_iff_subset_ne.mp de).2 (F.inj low ht e)
    have c := card_erase_add_one hx
    have d := card_lt_card b
    omega

variable (size : Fintype.card Y ≤ Fintype.card X)
include size

theorem ranks {S : Finset X} (hs : Lower S) : (F.f S).card = S.card := by
  have e : Lower (∅ : Finset X) := fun _ h => (not_mem_empty _ h).elim
  have u : Lower (univ : Finset X) := fun _ _ _ _ => mem_univ _
  have low := F.growth e hs (empty_subset _)
  have high := F.growth hs u (subset_univ _)
  have bound := card_le_univ (F.f (univ : Finset X))
  rw [card_univ] at high
  rw [card_empty] at low
  omega

theorem label_exists (x : X) :
    ∃ y, y ∈ F.f (insert x (strict x)) ∧ y ∉ F.f (strict x) := by
  have hx : x ∉ strict x := by simp
  have upper := F.ranks size (add_lower (strict_lower x) (Subset.refl _))
  have lower := F.ranks size (strict_lower x)
  rw [card_insert_of_not_mem hx] at upper
  by_contra h
  have sub : F.f (insert x (strict x)) ⊆ F.f (strict x) :=
    fun y hy => by by_contra g; exact h ⟨y,hy,g⟩
  have := card_le_card sub
  omega

def label (x : X) := Classical.choose (F.label_exists size x)

theorem absent {S : Finset X} (x : X) (hs : Lower S)
    (sub : strict x ⊆ S) (hx : x ∉ S) : F.label size x ∉ F.f S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : strict x = S
    · subst S
      exact (Classical.choose_spec (F.label_exists size x)).2
    obtain ⟨z,hz,inc,low⟩ := remove_last hs (strict_lower x)
      (Finset.ssubset_iff_subset_ne.mpr ⟨sub,e⟩)
    let B := S.erase z
    have de : B ⊂ S := erase_ssubset hz
    have hbx : x ∉ B := fun a => hx (de.1 a)
    have fresh := ih B de low inc hbx
    have good := add_lower low inc
    have a : F.label size x ∈ F.f (insert x B) :=
      F.mono (add_lower (strict_lower x) (Subset.refl _)) good
        (insert_subset_insert x inc) (Classical.choose_spec (F.label_exists size x)).1
    have hbc : B.card + 1 = S.card := card_erase_add_one hz
    have eq : insert (F.label size x) (F.f B) = F.f (insert x B) := by
      refine eq_of_subset_of_card_le (insert_subset a (F.mono low good (subset_insert _ _))) ?_
      rw [F.ranks size good,card_insert_of_not_mem hbx,card_insert_of_not_mem fresh,
        F.ranks size low]
    intro bad
    have e' : insert (F.label size x) (F.f B) = F.f S := by
      refine eq_of_subset_of_card_le (insert_subset bad (F.mono low hs de.1)) ?_
      rw [F.ranks size hs,card_insert_of_not_mem fresh,F.ranks size low,hbc]
    exact hx (F.inj good hs (eq.symm.trans e') ▸ mem_insert_self _ _)

theorem mem_label {S : Finset X} (x : X) (hs : Lower S) :
    F.label size x ∈ F.f S ↔ x ∈ S := by
  constructor
  · intro hy
    by_contra h
    have u : Lower (S ∪ strict x) := by
      intro i hi j hj
      rcases mem_union.mp hi with a|a
      · exact mem_union_left _ (hs a hj)
      · exact mem_union_right _ (strict_lower x a hj)
    exact F.absent size x u subset_union_right (by simp [h])
      (F.mono hs u subset_union_left hy)
  · intro hx
    have sub : strict x ⊆ S := fun _ ha => hs hx ((mem_strict _ _).mp ha).le
    exact F.mono (add_lower (strict_lower x) (Subset.refl _)) hs (insert_subset hx sub)
      (Classical.choose_spec (F.label_exists size x)).1

theorem reflects {x y : X} (h : F.label size x ≤ F.label size y) : x ≤ y := by
  have z := add_lower (strict_lower y) (Subset.refl _)
  have u := F.lower _ z
  have m := u ((F.mem_label size y z).mpr (mem_insert_self _ _)) h
  rcases mem_insert.mp ((F.mem_label size x z).mp m) with e|e
  · exact le_of_eq e
  · exact ((mem_strict _ _).mp e).le

theorem bijective : Function.Bijective (F.label size) := by
  have inj : Function.Injective (F.label size) :=
    fun _ _ e => le_antisymm (F.reflects size e.le) (F.reflects size e.ge)
  have b := Fintype.card_le_of_injective _ inj
  exact (Fintype.bijective_iff_injective_and_card (F.label size)).mpr ⟨inj,le_antisymm b size⟩

#print axioms growth
#print axioms mem_label
#print axioms reflects
#print axioms bijective
end MapOfIdeals
end
end IrvingLeather.Maximal
