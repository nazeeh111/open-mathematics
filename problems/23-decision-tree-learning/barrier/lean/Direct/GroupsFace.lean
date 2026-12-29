import Direct.GroupsLink

/-! Every hidden control set must meet every obstruction. -/
open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {I A : Type} {r : ℕ} {own : I → A} {g : A → Finset I → Prop}
    {f : Finset I → Prop}

def sectionOf (f : Finset I → Prop) (fixed word x : Finset I) : Prop :=
  f ((x \ fixed) ∪ (word ∩ fixed))

def Controls (r : ℕ) (f : Finset I → Prop) (c : Finset I) : Prop :=
  ∀ word, Product r (sectionOf f c word)

theorem WidthOn.restrict {L : I → Prop} (h : WidthOn r L f) (a z : Finset I) :
    WidthOn r L (sectionOf f a z) := by
  intro x hx
  obtain ⟨s, sl, cost, where_, force⟩ := h ((x \ a) ∪ (z ∩ a)) hx
  refine ⟨s \ a, ?_, (card_le_card sdiff_subset).trans cost, ?_, ?_⟩
  · intro i hi
    obtain ⟨is', na⟩ := mem_sdiff.mp hi
    rcases mem_union.mp (sl is') with left | right
    · exact (mem_sdiff.mp left).1
    · exact (na (mem_inter.mp right).2).elim
  · exact fun _ hi => where_ _ (mem_sdiff.mp hi).1
  · intro y hy
    apply force
    intro i hi
    rcases mem_union.mp (sl hi) with left | right
    · have ia := (mem_sdiff.mp left).2
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy (mem_sdiff.mpr ⟨hi,ia⟩),ia⟩)
    · exact mem_union_right _ right

theorem Split.restrict (h : Split r own g f) (a z : Finset I) :
    Split r own (fun i => sectionOf (g i) a z) (sectionOf f a z) :=
  ⟨fun i => (h.1 i).restrict _ _, fun _ => h.2 _⟩

theorem Product.restrict (h : Product r f) (a z : Finset I) :
    Product r (sectionOf f a z) := by
  obtain ⟨B, inst, at', v, agreement⟩ := h
  exact ⟨B, inst, at', _, agreement.restrict a z⟩

theorem Controls.extend {c a : Finset I} (h : Controls r f c) (sub : c ⊆ a) :
    Controls r f a := by
  intro z
  have eq : sectionOf (sectionOf f c z) a z = sectionOf f a z := by
    funext x
    unfold sectionOf
    apply congrArg f
    ext i
    by_cases low : i ∈ c
    · simp [low, sub low]
    · simp [low]
  rw [← eq]
  exact (h z).restrict _ _

theorem meets_failure {c a z : Finset I} (h : Controls r f c)
    (miss : ¬ Product r (sectionOf f a z)) : ∃ i ∈ c, i ∉ a := by
  by_contra no
  have sub : c ⊆ a := fun i hi => Classical.byContradiction fun ni => no ⟨i,hi,ni⟩
  exact miss (h.extend sub z)

end Direct.Groups
