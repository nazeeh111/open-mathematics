import Direct.AddressChoice

/-!
# Constructing a list of at most two relevant tests
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

/-- All exposed pools are nonempty and contained in the current coordinates. -/
theorem safe_pools (h : P ⊆ U) (p : Prime f P) (best : Best f U P X) :
    (repaired f P X).Nonempty ∧ repaired f P X ⊆ U ∧
    (second f P X).Nonempty ∧ second f P X ⊆ U := by
  obtain ⟨sub,ne⟩ := recorded best.1
  have a : repaired f P X ⊆ P := filter_subset _ _
  refine ⟨ne,a.trans h,?_⟩
  unfold second
  split
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨l,r⟩ := mem_repaired.mp hi
    exact ⟨r.nonempty p l,sub.trans sdiff_subset⟩
  · rename_i no
    exact ⟨sdiff_nonempty.mpr (fun b => no (Subset.antisymm a b)),sdiff_subset.trans h⟩

def sample (P : Finset I) : Finset I :=
  if a : P.Nonempty then {a.choose} else ∅

theorem sample_sub (P : Finset I) : sample P ⊆ P := by
  unfold sample
  split
  · rename_i a
    exact singleton_subset_iff.mpr a.choose_spec
  · exact empty_subset _

theorem sample_size (P : Finset I) : (sample P).card ≤ 1 := by
  unfold sample
  split <;> simp

theorem sample_hits (sub : P ⊆ C) (ok : P.Nonempty) :
    ∃ i ∈ sample P, i ∈ C := by
  rw [sample,dif_pos ok]
  exact ⟨ok.choose,mem_singleton_self _,sub ok.choose_spec⟩

def pair (f : Finset I → Prop) (P X : Finset I) : Finset I :=
  sample (repaired f P X) ∪ sample (second f P X)

def propose (f : Finset I → Prop) (U P : Finset I) : Finset I :=
  if h : (records f U P).Nonempty then pair f P (best_exists h).choose
  else sample P

def options (f : Finset I → Prop) (U : Finset I) : Finset I :=
  if h : f U then propose f U (reduce f U h) else ∅

theorem options_size (f : Finset I → Prop) (U : Finset I) : (options f U).card ≤ 2 := by
  unfold options
  split
  · unfold propose
    split
    · exact (card_union_le _ _).trans (Nat.add_le_add (sample_size _) (sample_size _))
    · exact (sample_size _).trans (by decide)
  · simp

theorem options_sub (f : Finset I → Prop) (U : Finset I) : options f U ⊆ U := by
  unfold options
  split
  · rename_i h
    obtain ⟨sub,p⟩ := reduce_spec h
    unfold propose
    split
    · rename_i a
      obtain ⟨_,l,_,r⟩ := safe_pools sub p (best_exists a).choose_spec
      exact union_subset ((sample_sub _).trans l) ((sample_sub _).trans r)
    · exact (sample_sub _).trans sub
  · exact empty_subset _

/-- The function producing the two candidates has no C argument. -/
theorem options_hit (inc : Monotone f) (flat : Flat f C) (top : f C)
    (bottom : ∀ Y, Disjoint Y C → ¬ f Y) (scope : C ⊆ U) :
    ∃ i ∈ options f U, i ∈ C := by
  have yes : f U := inc scope top
  rw [options,dif_pos yes]
  obtain ⟨h,p⟩ := reduce_spec yes
  unfold propose
  split
  · rename_i a
    have best := (best_exists a).choose_spec
    obtain ⟨l,_,r,_⟩ := safe_pools h p best
    rcases dichotomy inc flat top bottom scope p best with s|s
    · obtain ⟨i,u,c⟩ := sample_hits s l
      exact ⟨i,mem_union_left _ u,c⟩
    · obtain ⟨i,u,c⟩ := sample_hits s r
      exact ⟨i,mem_union_right _ u,c⟩
  · rename_i none
    have sub : reduce f U yes ⊆ C := by
      intro z hz
      by_contra outside
      obtain ⟨X,hx,_⟩ := shared inc flat top scope p (mem_sdiff.mpr ⟨hz,outside⟩)
      exact none ⟨X,hx⟩
    apply sample_hits sub
    by_contra empty
    have e := not_nonempty_iff_eq_empty.mp empty
    exact bottom _ (by rw [e]; simp) p.1

end Direct.Address
