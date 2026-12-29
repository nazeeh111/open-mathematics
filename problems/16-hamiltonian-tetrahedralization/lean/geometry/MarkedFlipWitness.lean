import MarkedFlipShape
import MarkedFlipPath

/-!
Finite checks for the two old hosts and the two old omissions.
The seven distinct site labels are transported by an injective map.
Both end marks are on genuine supporting planes.
-/

set_option Elab.async false
noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Mixed

def site : Fin 7 → Space := ![a,r,s,t,p,b,c]

theorem distinct_sites : Function.Injective site := by
  have eq : Finset.univ.image site = region := by
    rw [show (Finset.univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} by decide]
    simp only [Finset.image_insert,Finset.image_singleton]
    rfl
  have h : (Finset.univ.image site).card = (Finset.univ : Finset (Fin 7)).card := by
    rw [eq,seven,Finset.card_univ,Fintype.card_fin]
  exact fun _ _ e => Finset.injOn_of_card_image_eq h (Finset.mem_univ _) (Finset.mem_univ _) e

def used : Fin 2 → Finset (Fin 7) := ![{0,5,6},{5,2,6}]
def unused : Fin 2 → Finset (Fin 7) := ![{0,5,1},{5,2,3}]
def links : Fin 3 → Finset (Fin 7) := ![{0,6},{5,6},{2,6}]

def edges (i : Fin 3) := (links i).image site

theorem link_ends : edges 0 = {a,c} ∧ edges (Fin.last 2) = {s,c} := by
  constructor
  · change ({0,6} : Finset (Fin 7)).image site = _
    rw [Finset.image_insert,Finset.image_singleton]
    rfl
  · change ({2,6} : Finset (Fin 7)).image site = _
    rw [Finset.image_insert,Finset.image_singleton]
    rfl

theorem basic_steps (i : Fin 2) :
    ((edges i.castSucc).card = 2 ∧ edges i.castSucc ⊆ (used i).image site) ∧
    ((edges i.succ).card = 2 ∧ edges i.succ ⊆ (used i).image site) ∧
    edges i.castSucc ≠ edges i.succ := by
  have test : ∀ i : Fin 2,
      ((links i.castSucc).card = 2 ∧ links i.castSucc ⊆ used i) ∧
      ((links i.succ).card = 2 ∧ links i.succ ⊆ used i) ∧
      links i.castSucc ≠ links i.succ := by decide
  obtain ⟨⟨first,sub⟩,⟨last,sub'⟩,diff⟩ := test i
  have mono {S T : Finset (Fin 7)} (h : S ⊆ T) : S.image site ⊆ T.image site := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem site (h hj)
  exact ⟨⟨(Finset.card_image_of_injective _ distinct_sites).trans first,mono sub⟩,
    ⟨(Finset.card_image_of_injective _ distinct_sites).trans last,mono sub'⟩,
    fun e => diff (Finset.image_injective distinct_sites e)⟩

theorem rim_in : BoundaryMark region {p,a,c} := by
  refine ⟨score 0 (-1) 0,0,?_,?_, -b,?_⟩
  · norm_num [p,a,c,score_eval]
  · apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]
  · norm_num [b,score_eval]

theorem rim_out : BoundaryMark region {p,s,c} := by
  refine ⟨score (-1) (-8) 0,0,?_,?_, -a,?_⟩
  · norm_num [p,s,c,score_eval]
  · apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]
  · norm_num [a,score_eval]

#print axioms distinct_sites
#print axioms basic_steps

end PolytopeGeometry.MarkedFlip.Check.Mixed
