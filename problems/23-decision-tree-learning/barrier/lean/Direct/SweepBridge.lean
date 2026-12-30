import Direct.SweepFace

/-! A cheap union of two control parts cannot give a constant positive section. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

/-- The endpoints and their union give three live words. -/
def Neighbor (f : Finset I → Prop) (C A B : Finset I) : Prop :=
  Live f C A ∧ Live f C B ∧ Live f C (A ∪ B)

/-- A chain of live words with live joins. Its vertices are in the given interval. -/
inductive Path (f : Finset I → Prop) (C L H : Finset I) : Finset I → Finset I → Prop
| start {X} (low : L ⊆ X) (up : X ⊆ H) (live : Live f C X) : Path f C L H X X
| step {X Y Z} (prev : Path f C L H X Y) (low : L ⊆ Z) (up : Z ⊆ H)
    (good : Neighbor f C Y Z) : Path f C L H X Z

def Related (f : Finset I → Prop) (C A B : Finset I) : Prop :=
  Path f C (A ∩ B) (A ∪ B) A B

def position (P Q C R : Finset I) := ((P ∩ Q) ∪ R) ∩ C

theorem between (C : Finset I) (m : R ∈ face f P Q) :
    (P ∩ C) ∩ (Q ∩ C) ⊆ position P Q C R ∧
    position P Q C R ⊆ (P ∩ C) ∪ (Q ∩ C) := by
  constructor
  · intro i a
    obtain ⟨x,y⟩ := mem_inter.mp a
    exact mem_inter.mpr ⟨mem_union_left _
      (mem_inter.mpr ⟨(mem_inter.mp x).1, (mem_inter.mp y).1⟩), (mem_inter.mp x).2⟩
  · intro i a
    obtain ⟨x,y⟩ := mem_inter.mp a
    rcases mem_union.mp x with z|z
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp z).1, y⟩)
    rcases mem_union.mp ((on_face.mp m).1 z) with b|b
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_sdiff.mp b).1,y⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨(mem_sdiff.mp b).1,y⟩)

theorem live_of (inc : Monotone f) (yes : f R) (part : R ∩ C ⊆ A) (no : ¬ f A) :
    Live f C A := by
  refine ⟨⟨R \ C, disjoint_left.mpr fun _ t => (mem_sdiff.mp t).2, ?_⟩,⟨∅, by simp, by simpa using no⟩⟩
  have sub : R ⊆ A ∪ (R \ C) := by
    intro i hi
    by_cases b : i ∈ C
    · exact mem_union_left _ (part (mem_inter.mpr ⟨hi,b⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,b⟩)
  exact inc sub yes

theorem share (inc : Monotone f) (a : R ∈ face f P Q) (b : S ∈ face f P Q)
    (neg : (R ∩ C) ∪ (S ∩ C) ∉ face f P Q) :
    Neighbor f C (position P Q C R) (position P Q C S) := by
  obtain ⟨r,x⟩ := on_face.mp a
  obtain ⟨s,y⟩ := on_face.mp b
  have notop : ¬ f (position P Q C R ∪ position P Q C S) := by
    intro z
    apply neg
    refine on_face.mpr ⟨union_subset (inter_subset_left.trans r)
      (inter_subset_left.trans s), inc ?_ z⟩
    apply union_subset
    · unfold position
      rw [union_inter_distrib_right]
      exact union_subset_union inter_subset_left subset_union_left
    · unfold position
      rw [union_inter_distrib_right]
      exact union_subset_union inter_subset_left subset_union_right
  exact ⟨live_of inc x Subset.rfl (fun h => notop (inc subset_union_left h)),
    live_of inc y Subset.rfl (fun h => notop (inc subset_union_right h)),
    live_of inc x subset_union_left notop⟩

theorem prime_live (inc : Monotone f) (p : Prime f P) (sub : ¬P ⊆ C) :
    Live f C (P ∩ C) := by
  apply live_of inc p.1 Subset.rfl
  intro bad
  have e := p.2 (P ∩ C) inter_subset_left bad
  have h : P ∩ C ⊆ C := inter_subset_right
  rw [e] at h
  exact sub h

end Direct.Sweep
