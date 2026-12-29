import MarkedFlipAppend
import MarkedFlipMixed

/-!
The five concrete cells and all six contacts, in order. The proof
checks the exact traversal, including the seam of the two exchanges.
-/

set_option Elab.async false
noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Mixed
open FiveSite

def chain : Fin 5 → Finset Space :=
  ![{p,a,c,r}, {a,b,c,r}, {p,b,c,r}, {p,b,c,t}, {p,s,c,t}]

theorem cells_match : appended pairR pairL = chain := by
  funext i
  change Fin 5 at i
  fin_cases i <;> rfl

theorem exact_mesh : HamiltonianMesh region chain := by
  have h := appended_mesh region pairR pairL sub_right sub_left two_hulls sides common_mark
  rw [cells_match] at h
  exact h

private theorem overlap (u v : Space) (F : Finset Space) (ne : u ≠ v) :
    insert u F ∩ insert v F = F := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_insert]
  constructor
  · rintro ⟨h,k⟩
    rcases h with hx | hx
    · exact k.resolve_left (fun e => ne (hx.symm.trans e))
    · exact hx
  · exact fun h => ⟨.inr h,.inr h⟩

private theorem move_last (P B C R : Space) :
    ({P,B,C,R} : Finset Space) = insert R {P,B,C} := by
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

private theorem contacts_of (P A B C R S T : Space)
    (pb : P ≠ B) (ap : A ≠ P) (rt : R ≠ T) (bs : B ≠ S) :
    ({P,A,C} : Finset Space) ⊆ {P,A,C,R} ∧
    ({P,A,C,R} : Finset Space) ∩ {A,B,C,R} = {A,C,R} ∧
    ({A,B,C,R} : Finset Space) ∩ {P,B,C,R} = {B,C,R} ∧
    ({P,B,C,R} : Finset Space) ∩ {P,B,C,T} = {P,B,C} ∧
    ({P,B,C,T} : Finset Space) ∩ {P,S,C,T} = {P,C,T} ∧
    ({P,S,C} : Finset Space) ⊆ {P,S,C,T} := by
  refine ⟨by simp [Finset.insert_subset_iff],?_,overlap A P _ ap,?_,?_,
    by simp [Finset.insert_subset_iff]⟩
  · rw [Finset.insert_comm A B]
    exact overlap P B _ pb
  · rw [move_last P B C R,move_last P B C T]
    exact overlap R T _ rt
  · rw [Finset.insert_comm P B,Finset.insert_comm P S]
    exact overlap B S _ bs

theorem exact_contacts :
    ({p,a,c} : Finset Space) ⊆ chain 0 ∧ chain 0 ∩ chain 1 = {a,c,r} ∧
    chain 1 ∩ chain 2 = {b,c,r} ∧ chain 2 ∩ chain 3 = {p,b,c} ∧
    chain 3 ∩ chain 4 = {p,c,t} ∧ ({p,s,c} : Finset Space) ⊆ chain 4 := by
  have e0 : chain 0 = {p,a,c,r} := rfl
  have e1 : chain 1 = {a,b,c,r} := rfl
  have e2 : chain 2 = {p,b,c,r} := rfl
  have e3 : chain 3 = {p,b,c,t} := rfl
  have e4 : chain 4 = {p,s,c,t} := rfl
  rw [e0,e1,e2,e3,e4]
  apply contacts_of
  · intro h
    have eq := congrFun h 1
    norm_num [p,b] at eq
  · intro h
    have eq := congrFun h 0
    norm_num [a,p] at eq
  · intro h
    have eq := congrFun h 0
    norm_num [r,t] at eq
  · intro h
    have eq := congrFun h 0
    norm_num [b,s] at eq

#print axioms exact_mesh
#print axioms exact_contacts

end PolytopeGeometry.MarkedFlip.Check.Mixed
