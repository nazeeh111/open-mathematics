import Direct.Touching

/-! A union of rules may overlap arbitrarily. Ambient prescriptions can
first be collected into one auxiliary DNF. Its sensitive coordinates
pay for all preimages together. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Overlap

variable {I : Type} [Fintype I] [DecidableEq I]

def inside (F : Finset (Input I)) (v : ℕ) (x : Input I) : Bool :=
  decide (∃ T : Finset I, T.card ≤ v ∧ ∀ z, Agrees T z x → z ∈ F)

/-- All cubes contained in U with an ambient forcing pattern on
free coordinates. -/
def admissible (U F : Finset (Input I)) (v : ℕ) (x : Input I) :=
  ∃ S : Finset I, (∀ z, Agrees S z x → z ∈ U) ∧
    ∃ (T : Finset I) (y : Input I), T.card ≤ v ∧ Disjoint S T ∧
      ∀ z, Agrees T z y → z ∈ F

theorem ambient (U F B : Finset (Input I)) (v : ℕ) :
    (univ.filter (admissible U (F ∪ B) v)).card ≤ ((U ∩ F) ∪ B).card * 2^v := by
  apply Normal.charge (f := inside (F ∪ B) v)
  · intro x hx
    obtain ⟨S,sub,T,y,cap,dis,forces⟩ := (mem_filter.mp hx).2
    right
    refine ⟨S,?_,?_⟩
    · let z : Input I := fun i => if i ∈ T then y i else x i
      have ok : Agrees S z x := fun i hi => if_neg (disjoint_left.mp dis hi)
      have hold : Agrees T z y := fun _ hi => if_pos hi
      refine ⟨z,ok,decide_eq_true ?_⟩
      exact ⟨T,cap,fun u hu => forces u (fun i hi => (hu i hi).trans (hold i hi))⟩
    intro z agree yes
    obtain ⟨Q,_,all⟩ := of_decide_eq_true yes
    rcases mem_union.mp (all z (fun _ _ => rfl)) with hit|exc
    · exact mem_union_left _ (mem_inter.mpr ⟨sub _ agree,hit⟩)
    exact mem_union_right _ exc
  intro y yes
  obtain ⟨T,cap,all⟩ := of_decide_eq_true yes
  refine (Normal.bound (S := T) ?_).trans cap
  intro z eq
  rw [yes]
  refine decide_eq_true ?_
  exact ⟨T,cap,fun u hu => all u (fun i hi => (hu i hi).trans (eq i hi))⟩

theorem ambient_tight (y : Input I) :
    (univ.filter (admissible univ {y} (Fintype.card I))).card =
      ((univ : Finset (Input I)) ∩ {y}).card * 2^Fintype.card I := by
  have all (x : Input I) : admissible univ {y} (Fintype.card I) x := by
    refine ⟨∅,fun z _ => mem_univ _,univ,y,(by simp),by simp,?_⟩
    intro z h
    exact mem_singleton.mpr (funext fun i => h i (mem_univ _))
  have e : univ.filter (admissible univ {y} (Fintype.card I)) = univ := by
    ext x
    exact mem_filter.trans (and_iff_left (all x))
  rw [e]
  simp [Input,Fintype.card_fun]

end Direct.Overlap
