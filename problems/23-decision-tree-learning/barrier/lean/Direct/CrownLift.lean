import Direct.CompareTerm

/-! Projection and freshness for each new signed term in a child cell. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

open Direct.Compare

variable {I : Type} [DecidableEq I] [Fintype I] {f : Labels I} {b : Bool}
    {A X C R : Finset I}

def favorablePins (A X : Finset I) (b : Bool) := if b then X else A \ X

def cellTerm (f : Labels I) (b : Bool) (A X R : Finset I) :=
  Disjoint R A ∧ Compare.phase f b (R ∪ favorablePins A X b) ∧
    ∀ T, T ⊆ R → Compare.phase f b (T ∪ favorablePins A X b) → R ⊆ T

def projects (f : Labels I) (b : Bool) (A X C : Finset I) :=
  C ∩ A ⊆ favorablePins A X b ∧ cellTerm f b A X (C \ A)

omit [Fintype I] in
theorem pins_in (sub : X ⊆ A) (b : Bool) : favorablePins A X b ⊆ A := by
  cases b
  · exact sdiff_subset
  exact sub

theorem lift_term (up : Monotone f) (sub : X ⊆ A) (t : cellTerm f b A X R) :
    ∃ C, minimal f b C ∧ projects f b A X C ∧ C \ A = R := by
  obtain ⟨C,p,m⟩ := shrink t.2.1
  have q : C ∩ A ⊆ favorablePins A X b := by
    intro i hi
    obtain ⟨ci,ai⟩ := mem_inter.mp hi
    exact (mem_union.mp (p ci)).resolve_left
      (fun ir => disjoint_left.mp t.1 ir ai)
  have left : C \ A ⊆ R := by
    intro i hi
    obtain ⟨ci,ai⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (p ci)).resolve_right (fun v => ai (pins_in sub b v))
  have right : R ⊆ C \ A := by
    apply t.2.2 _ left
    apply phase_mono up b _ m.1
    intro i hi
    by_cases e : i ∈ A
    · exact mem_union_right _ (q (mem_inter.mpr ⟨hi,e⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,e⟩)
  have equality := Subset.antisymm left right
  exact ⟨C,m,⟨q,by rwa [equality]⟩,equality⟩

def sent (f : Labels I) (K : ListOf I) (b : Bool) (A X : Finset I) :=
  (K.filter (projects f b A X)).image (fun C => C \ A)

theorem projected_member {K : ListOf I} :
    R ∈ sent f K b A X ↔ ∃ C ∈ K, projects f b A X C ∧ C \ A = R := by
  simp [sent,and_assoc]

theorem lift_fresh (up : Monotone f) (sub : X ⊆ A) (t : cellTerm f b A X R)
    (K : ListOf I) (new : R ∉ sent f K b A X) :
    ∃ C, minimal f b C ∧ C ∉ K ∧ C \ A = R := by
  obtain ⟨C,m,p,e⟩ := lift_term up sub t
  exact ⟨C,m,fun h => new (projected_member.mpr ⟨C,h,p,e⟩),e⟩

end Direct.Crown
