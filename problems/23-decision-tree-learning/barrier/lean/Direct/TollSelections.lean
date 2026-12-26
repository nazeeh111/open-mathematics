import Direct.TollSplitSum
import Direct.CrownSpan

/-! Simultaneously exposed disjoint subfunctions have additive cherry costs. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
    {S : J → Finset I} {g : J → Fb I} {A : Finset J} {P : Finset I}
    {f : Fb I} {n : ℕ}

/-- For each index some assignment outside the same P produces exactly
that child's function, irrespective of all other selected inputs. -/
def selections (P : Finset I) (f : Fb I) (A : Finset J) (g : J → Fb I) : Prop :=
  ∀ i ∈ A, ∃ z, slice f P z = g i

omit [Fintype I] [DecidableEq J] in
theorem selections.inside (h : selections P f A g) {r : I} (yes : r ∈ P) (b : Bool) :
    selections P (atBit f r b) A (fun i => atBit (g i) r b) := by
  intro j hj
  obtain ⟨z,p⟩ := h j hj
  exact ⟨z, by rw [slice_inner f z yes,p]⟩

omit [Fintype I] in
theorem selections.outside (h : selections P f A g) {r : I} (off : r ∉ P) :
    ∃ T : Finset J, selections P (atBit f r false) (A ∩ T) g ∧
      selections P (atBit f r true) (A \ T) g := by
  let T := A.filter (fun i => ∃ z, slice f P z = g i ∧ z r = false)
  refine ⟨T,?_,?_⟩
  · intro i hi
    obtain ⟨z,v,eq⟩ := (mem_filter.mp (mem_inter.mp hi).2).2
    refine ⟨z,?_⟩
    rw [slice_outer f _ off,← eq,pin_self,v]
  intro i hi
  obtain ⟨m,t⟩ := mem_sdiff.mp hi
  obtain ⟨z,v⟩ := h i m
  have eq : z r = true := Bool.eq_true_of_not_eq_false (fun e => t (mem_filter.mpr ⟨m,z,v,e⟩))
  refine ⟨z,?_⟩
  rw [slice_outer f _ off,← eq,pin_self,v]

theorem selections.additive (d : Independent S g) (h : selections P f A g) (tree : Ch f n) :
    (∑ i ∈ A, V (g i)) ≤ n := by
  induction tree generalizing A g with
  | leaf c =>
    have each : ∀ i ∈ A, V (g i) = 0 := by
      intro i hi
      obtain ⟨z,e⟩ := h i hi
      rw [← e]
      exact V_flat c
    exact (sum_eq_zero each).le
  | @ask f r l m lo hi left right =>
    by_cases yes : r ∈ P
    · have a := left (d.fixed r false) (h.inside yes false)
      have b := right (d.fixed r true) (h.inside yes true)
      exact (d.split A r).trans (max_le_max le_rfl (Nat.add_le_add a b))
    obtain ⟨T,a,b⟩ := h.outside yes
    have s := Nat.add_le_add (left d a) (right d b)
    have dis : Disjoint (A ∩ T) (A \ T) :=
      disjoint_left.mpr (fun _ e u => (mem_sdiff.mp u).2 (mem_inter.mp e).2)
    have all : (A ∩ T) ∪ (A \ T) = A := by
      ext j
      by_cases yes' : j ∈ T <;> simp [yes']
    rw [← sum_union dis, all] at s
    exact s.trans (le_max_right _ _)

theorem selections.bound (d : Independent S g) (h : selections P f A g) :
    (∑ i ∈ A, V (g i)) ≤ V f :=
  h.additive d (V_realized f)

end Direct.Toll
