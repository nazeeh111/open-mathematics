import Direct.SectionSplice

/-!
# Recovering the exterior predicate

The split into internal and exterior coordinates is used only in the proof.
Among the subfamilies of retained blocks, the internal subfamily suffices.
Overwriting its union from any satisfying word leaves exactly the exterior
predicate, even if no internal block is retained.
-/

open Finset UniformBarrier
namespace Direct.Section.Splice

variable {I : Type} [DecidableEq I] {E A : Event I} {K : Input I → Prop}
    {P : I → Finset I} {C D : Finset I} {w : Input I} {i : I}

structure Split (E : Event I) (D : Finset I) (A : Event I) (K : Input I → Prop) : Prop where
  inside : ∀ x y, Agrees D x y → A x = A y
  outside : ∀ x y, (∀ i, i ∉ D → x i = y i) → (K x ↔ K y)
  event : ∀ x, E x = true ↔ A x = true ∧ K x

theorem Split.paste (s : Split E D A K) (hw : E w = true) (x : Input I) :
    E (splice D w x) = true ↔ K x := by
  have inside : A (splice D w x) = A w :=
    s.inside _ _ (fun i hi => by simp [splice, hi])
  have outside : K (splice D w x) ↔ K x :=
    s.outside _ _ (fun i hi => by simp [splice, hi])
  rw [s.event, inside, outside, ((s.event _).mp hw).1, and_iff_right rfl]

theorem Split.good (s : Split E D A K) : Good E D :=
  fun _ _ hx hy => (s.paste hx _).mpr ((s.event _).mp hy).2

variable [Fintype I]

def selected (E : Event I) (P : I → Finset I) (D : Finset I) :=
  (retained E P).filter fun C => C ⊆ D

theorem selected_sub (E : Event I) (P : I → Finset I) (D : Finset I) :
    (selected E P D).biUnion id ⊆ D := by
  intro j hj
  obtain ⟨C, hc, hjc⟩ := mem_biUnion.mp hj
  exact (mem_filter.mp hc).2 hjc

theorem Factors.selected_recovers (h : Factors E P) (s : Split E D A K)
    (hw : E w = true) (x : Input I) :
    E (splice ((selected E P D).biUnion id) w x) = true ↔ K x := by
  let U := (selected E P D).biUnion id
  have sub : U ⊆ D := selected_sub E P D
  constructor
  · intro yes
    apply (s.outside (splice U w x) x ?_).mp ((s.event _).mp yes).2
    exact fun j hj => by simp [splice, show j ∉ U from fun hj' => hj (sub hj')]
  intro active
  apply (h.product ⟨w, hw⟩ _).mpr
  intro C hc
  by_cases omitWord : ∃ y, ¬ Projects E C y
  · by_cases internal : C ⊆ D
    · have hs : C ∈ selected E P D :=
        mem_filter.mpr ⟨mem_retained.mpr ⟨hc, omitWord⟩, internal⟩
      refine ⟨w, hw, ?_⟩
      intro j hj
      have hu : j ∈ U := mem_biUnion.mpr ⟨C, hs, hj⟩
      change w j = splice U w x j
      simp [splice, hu]
    refine ⟨splice D w x, (s.paste hw x).mpr active, ?_⟩
    intro j hj
    have out : j ∉ D := by
      intro hd
      obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      have small := h.refines _ s.good j hd
      rw [h.coherent i j hj] at small
      exact internal small
    change splice D w x j = splice U w x j
    simp [splice, out, show j ∉ U from fun hj' => out (sub hj')]
  exact Classical.byContradiction fun bad => omitWord ⟨_, bad⟩

/-- The subset is fixed before the satisfying word is chosen. -/
theorem Factors.recover (h : Factors E P) (s : Split E D A K) :
    ∃ S ⊆ retained E P, S.biUnion id ⊆ D ∧
      ∀ w, E w = true → ∀ x, E (splice (S.biUnion id) w x) = true ↔ K x :=
  ⟨selected E P D, filter_subset _ _, selected_sub _ _ _,
    fun _ hw => h.selected_recovers s hw⟩

end Direct.Section.Splice
