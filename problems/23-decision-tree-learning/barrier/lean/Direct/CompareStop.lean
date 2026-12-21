import Direct.CompareOptimal

/-! A level pattern occurs exactly when every earlier prefix is nonconstant and the last pin forces the label. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

/-- A b-leaf with final coordinate j in a prefix V. The favorable
answers are X. Before j, including on all earlier prefixes, both
endpoint answers occur. -/
def ends (f : Labels I) (b : Bool) (V : Finset I) (j : I) (X : Finset I) :=
  X ⊆ V ∧ phase f b X ∧
    ∀ U ⊆ V.erase j, ¬ phase f b (X ∩ U) ∧ phase f b ((X ∩ U) ∪ (univ \ U))

theorem stops {f : Labels I} (up : Monotone f) (b : Bool) (V : Finset I)
    (j : I) (X : Finset I) : terminal f b V j X ↔ ends f b V j X := by
  constructor
  · rintro ⟨a,_,u,v⟩
    refine ⟨a,u,fun U h => ⟨?_,?_⟩⟩
    · intro wrong
      refine v (phase_mono up b ?_ wrong)
      intro t ht
      obtain ⟨x,y⟩ := mem_inter.mp ht
      exact mem_erase.mpr ⟨(mem_erase.mp (h y)).1,x⟩
    refine phase_mono up b ?_ u
    intro t x
    by_cases e : t ∈ U
    · exact mem_union_left _ (mem_inter.mpr ⟨x,e⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,e⟩)
  rintro ⟨a,u,v⟩
  have n := (v _ Subset.rfl).1
  have eq : X ∩ V.erase j = X.erase j := by
    ext t
    simp only [mem_inter,mem_erase]
    exact ⟨fun w => ⟨w.2.1,w.1⟩,fun w => ⟨w.2,w.1,a w.2⟩⟩
  rw [eq] at n
  refine ⟨a,?_,u,n⟩
  by_contra no
  rw [erase_eq_of_not_mem no] at n
  exact n u

theorem confirmed {f : Labels I} {K : Bool → ListOf I} {π : I → ℕ}
    (up : Monotone f) (good : ∀ b, K b ⊆ full f b)
    (done : ∀ j b X, ends f b (prefixSet π j) j X → generates (K b) X) (j : I) :
    bucket f (full f) (prefixSet π j) j = bucket f K (prefixSet π j) j := by
  apply Subset.antisymm _ (monotone_bucket _ good Subset.rfl _)
  intro p h
  have t := full_bucket.mp h
  exact mem_filter.mpr ⟨mem_univ _,t,done j _ _ ((stops up _ _ _ _).mp t)⟩

/-- No cardinality factor in the optimum of the level objective. -/
theorem exact_peak {f : Labels I} {K : Bool → ListOf I} {π σ : I → ℕ} {P : ℕ}
    (up : Monotone f) (good : ∀ b, K b ⊆ full f b)
    (done : ∀ j b X, ends f b (prefixSet π j) j X → generates (K b) X)
    (g : peels f K π) (other : peaks f (full f) σ P) :
    peaks f (full f) π P := by
  intro j
  rw [confirmed up good done]
  exact optimal good g other j

end Direct.Compare
