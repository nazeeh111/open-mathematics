import PeakLabels
import PeakLevel

/-! Charge all available unmarked artificial labels at central offsets.
The ordinal in a sample is a second coordinate. Each pair of a
residue and an ordinal is available at most once over the board. -/
namespace PalletLoading.Central.Columns
open Finset Lines Samples Circle

variable {n Q d u v m x y p q : ℕ} {Z : Fin n → Box} {D : ℕ → ℕ}

def openLabels (Z : Fin n → Box) (d u v x : ℕ) :=
  labelSet Z d x \ marked u v

def capacity (Z : Fin n → Box) (d u v x : ℕ) :=
  (openLabels Z d u v x).card * Circle.charge (side d) (x%side d)

def places (Z : Fin n → Box) (d u v x : ℕ) :=
  if Circle.charge (side d) (x%side d)=1
  then (openLabels Z d u v x).image (fun p => (x%side d,ordinal Z d x p))
  else ∅

theorem places_card : (places Z d u v x).card=capacity Z d u v x := by
  have binary : Circle.charge (side d) (x%side d) ≤ 1 := by
    unfold Circle.charge
    split <;> decide
  unfold places capacity
  split
  next yes =>
    rw [yes,mul_one]
    apply card_image_of_injOn
    intro p hp q hq eq
    have a := (ordinal_bounds (Z:=Z) (d:=d) (x:=x) (p:=p) (mem_sdiff.mp hp).1).2.2
    have b := (ordinal_bounds (Z:=Z) (d:=d) (x:=x) (p:=q) (mem_sdiff.mp hq).1).2.2
    have e : ordinal Z d x p=ordinal Z d x q := congrArg Prod.snd eq
    omega
  next no =>
    rw [show Circle.charge (side d) (x%side d)=0 by omega,mul_zero,card_empty]

theorem places_mem {a : ℕ × ℕ} (e : a∈places Z d u v x) :
    Circle.charge (side d) (x%side d)=1 ∧ a.1=x%side d ∧
    ∃ p∈openLabels Z d u v x, a.2=ordinal Z d x p := by
  unfold places at e
  split at e
  next yes =>
    obtain ⟨p,hp,rfl⟩ := mem_image.mp e
    exact ⟨yes,rfl,p,hp,rfl⟩
  next => simp at e

theorem places_before (xy : x<y) :
    Disjoint (places Z d u v x) (places Z d u v y) := by
  rw [disjoint_left]
  intro a left right
  obtain ⟨_,rx,p,hp,e⟩ := places_mem left
  obtain ⟨_,ry,q,hq,f⟩ := places_mem right
  have gap := pref_gap xy (rx.symm.trans ry) (A d Z)
  have lp := ordinal_bounds (Z:=Z) (d:=d) (x:=x) (p:=p) (mem_sdiff.mp hp).1
  have lq := ordinal_bounds (Z:=Z) (d:=d) (x:=y) (p:=q) (mem_sdiff.mp hq).1
  omega

theorem Clean.supply (s : Clean d Q Z u v m D) (h : Case d Q) :
    (∑ x ∈ highs d Q Z D, capacity Z d u v x) ≤ 8*(4-u) := by
  let P := highs d Q Z D
  let F := places Z d u v
  have pair : (↑P : Set ℕ).PairwiseDisjoint F := by
    intro x _ y _ ne
    rcases lt_or_gt_of_ne ne with less|more
    · exact places_before less
    · exact (places_before more).symm
  have sub : P.biUnion F ⊆ Ico (side d-19) (side d-11) ×ˢ Ioc u 4 := by
    intro a ha
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp ha
    obtain ⟨central,first,p,hp,second⟩ := places_mem e
    obtain ⟨good,no⟩ := mem_sdiff.mp hp
    have lim := (s.label_bound hx good).2 no
    apply mem_product.mpr
    rw [first,second]
    refine ⟨mem_Ico.mpr ?_,mem_Ioc.mpr lim.2⟩
    unfold Circle.charge at central
    split at central <;> omega
  have bound := card_le_card sub
  rw [card_biUnion pair,card_product,Nat.card_Ico,Nat.card_Ioc] at bound
  have size : side d-11-(side d-19)=8 := by have := h.size; unfold side; omega
  unfold F at bound
  simp only [places_card,size] at bound
  exact bound

theorem projected_posts (d Q : ℕ) (U : ℕ → ℕ) :
    posts (side d) (sample d Q U) (range (side d))=
      ∑ x∈range (wall d Q), U x*Circle.charge (side d) (x%side d) := by
  have hb : 0<side d := by unfold side; omega
  have all : axis 0 (wall d Q)=range (wall d Q) := by
    ext
    simp [axis_mem]
  unfold posts sample cols res
  simp only [all,sum_filter,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [ite_mul,sum_ite_eq,Nat.mod_lt _ hb]

theorem Clean.demand (s : Clean d Q Z u v m D) (h : Case d Q)
    (g : Good Z (wall d Q) (roof d) 19 (side d))
    {I : Finset (Fin n)} {U : ℕ → ℕ} (c : Choice d Q Z D I U) :
    8*(4-u) < (7-u*v)*(∑ x∈range (wall d Q), U x*Circle.charge (side d) (x%side d)) := by
  obtain ⟨r,_,zero,ordinaryR⟩ := s.ordinary_exists
  have hr : r<side d-30 := by
    unfold ordinary at ordinaryR
    split at ordinaryR <;> omega
  have budget := s.budget
  obtain ⟨two,need⟩ := (s.balance h g c).needed (d:=d) rfl hr zero s.defects (by omega)
  change 8≤m+posts (side d) (sample d Q U) (range (side d)) at need
  rw [projected_posts] at need
  exact (Lift.shortage budget.le two).trans_le (Nat.mul_le_mul_left _ (by omega))

#print axioms places_before
#print axioms Clean.supply
#print axioms projected_posts
#print axioms Clean.demand
end PalletLoading.Central.Columns
