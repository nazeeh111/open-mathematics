import PCUpper
import PCCosets
import FourInvolutions

/-!
The endpoint before specializing the checked numerical identities.
In addition to the order of the actual universal group, this gives its
class, binary lower central dimensions, and a length bound for every
admissible four-mark generated group.
-/

namespace UniversalInvolutionGroup.PC

open ColourDescent
open Certificate
set_option exponentiation.threshold 300

theorem cover_models {n : Nat} (h : HasOrder n) {A : Type u} (N : Model 4 A)
    (gen : ∀ x, ∃ t, UniversalInvolutionGroup.eval N t = x) :
    ∃ l : List A, l.length = n ∧ ∀ x, x ∈ l := by
  obtain ⟨l,len,_,cov⟩ := h
  refine ⟨l.map (lift N), by rw [List.length_map,len], ?_⟩
  intro x
  obtain ⟨v,rfl⟩ := lift_surjective N gen x
  exact List.mem_map.mpr ⟨v,cov v,rfl⟩

theorem upper_not_nine (h : ClassTen) : ¬ ∀ x, U.UpperTerm 9 x := by
  intro all
  have aux (k r : Nat) (e : k + r = 9) (x : G4) (hx : Lower r x) :
      U.UpperTerm k x := by
    induction r generalizing k x with
    | zero =>
      have eq : k = 9 := by omega
      subst k
      exact all x
    | succ r ih =>
      have closed : U.Closed (U.UpperTerm k) :=
        ⟨U.upper_one k, U.upper_mul,U.upper_inv⟩
      exact hx _ closed (fun y hy z => ih (k+1) (by omega) y hy z)
  obtain ⟨x,hx,ne⟩ := h.2
  exact ne (aux 0 9 rfl x hx)

theorem endpoint (numbering : Numbering) (equations : PassRange checkAt 0 size)
    (cover : PassRange coverAt 0 224) (laws : Admissible table) :
    HasOrder (2^268) ∧ ClassTen ∧ Factors ∧
    (∀ x, U.UpperTerm 10 x) ∧ ¬ ∀ x, U.UpperTerm 9 x := by
  obtain ⟨A,⟨C⟩⟩ := consistent equations cover
  have rel := rules_exact numbering equations
  have unique := masks_distinct C laws
  have cls := class_exact rel unique
  exact ⟨exact_order C laws table_defines (cover_upper numbering equations),
    cls, all_factors rel unique, height_ten rel, upper_not_nine cls⟩

/-- Exact cardinality also given by unique 268-bit normal coordinates
    in the ordinary group itself. -/
theorem unique_coordinates (rel : Presented)
    (existsModel : ∃ A : Type, Nonempty (Coordinates table A)) (laws : Admissible table) :
    ∀ x : G4, ∃ i : Fin (2^268), repr U basis i.val = x ∧
      ∀ j : Fin (2^268), repr U basis j.val = x → j = i := by
  obtain ⟨A,⟨C⟩⟩ := existsModel
  intro x
  obtain ⟨i,_,h⟩ := lower_repr (x := x) rel (by decide : 0 ≤ 10) trivial
  exact ⟨i,h,fun j e => masks_distinct C laws j i (e.trans h.symm)⟩

/-- The sharp upper and lower bounds stated with involutions of order
    exactly two. Every admissible target is allowed, including infinite
    ones a priori. -/
theorem sharp_order (rel : Presented) (cover : ∃ l : List G4, l.length = 2^268 ∧ ∀ x, x ∈ l)
    (existsModel : ∃ A : Type, Nonempty (Coordinates table A)) (laws : Admissible table) :
    U.FourInvolutions gen ∧ (∀ i j : Fin 4, i ≠ j → gen i ≠ gen j) ∧
    (∀ x : G4, ∃ i : Fin (2^268), repr U basis i.val = x ∧
      ∀ j : Fin (2^268), repr U basis j.val = x → j = i) ∧
    ∀ (A : Type u) (G : GroupLaws A) (s : Fin 4 → A), G.FourInvolutions s →
      ∃ l : List A, l.length ≤ 2^268 ∧ l.Nodup ∧ ∀ x, x ∈ l :=
  ⟨four_witness.1,four_witness.2,unique_coordinates rel existsModel laws,
    fun _ => involution_bound cover⟩

#print axioms sharp_order
#print axioms endpoint

end UniversalInvolutionGroup.PC
