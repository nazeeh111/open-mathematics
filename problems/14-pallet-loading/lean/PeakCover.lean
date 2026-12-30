import PeakSupply
import PeakBoundary
import BlockCut

/-! A block has an elevenfold interval cover by the physical
projections and the artificial labels. Disallow the boundary
tiles and marked labels. A cheap remaining layer exists. -/
namespace PalletLoading.Central.Columns
open Finset Lines

variable {n d Q u v m x y z : ℕ} {Z : Fin n → Box} {D : ℕ → ℕ}
  {P F : Finset ℕ} {t : Finset (Fin n ⊕ ℕ)}

def candidates (Z : Fin n → Box) (P : Finset ℕ) (u v : ℕ) :=
  (tiles Z P).disjSum (range (4*v+u+1))

def rejected (Z : Fin n → Box) (F : Finset ℕ) (u v : ℕ) (i : Fin n ⊕ ℕ) :=
  i∈(tiles Z F).disjSum (marked u v)

instance (Z : Fin n → Box) (F : Finset ℕ) (u v : ℕ) (i : Fin n ⊕ ℕ) :
    Decidable (rejected Z F u v i) := by unfold rejected; infer_instance

def occurs (Z : Fin n → Box) (d : ℕ) (i : Fin n ⊕ ℕ) (x : ℕ) :=
  Sum.elim (fun j => touch Z j x) (fun p => p∈labelSet Z d x) i

instance (Z : Fin n → Box) (d : ℕ) (i : Fin n ⊕ ℕ) (x : ℕ) :
    Decidable (occurs Z d i x) := by
  cases i with
  | inl j => exact inferInstanceAs (Decidable (touch Z j x))
  | inr p => exact inferInstanceAs (Decidable (p ∈ labelSet Z d x))

def artificial (Z : Fin n → Box) (d : ℕ) (t : Finset (Fin n ⊕ ℕ)) (x : ℕ) :=
  (t.toRight ∩ labelSet Z d x).card

theorem occurs_card :
    (t.filter (fun i => occurs Z d i x)).card =
      hits Z t.toLeft x + artificial Z d t x := by
  have e : t.filter (fun i => occurs Z d i x) =
      (t.toLeft.filter (fun i => touch Z i x)).disjSum (t.toRight ∩ labelSet Z d x) := by
    ext i
    cases i <;> simp [occurs]
  rw [e,card_disjSum]
  rfl

theorem Clean.total_occurs (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (sub : P⊆highs d Q Z D) (hx : x∈P) :
    ((candidates Z P u v).filter (fun i => occurs Z d i x)).card=11 := by
  rw [occurs_card,candidates,toLeft_disjSum,artificial,toRight_disjSum]
  have trim : hits Z (tiles Z P) x = hits Z univ x := by
    have e : (tiles Z P).filter (fun i => touch Z i x) =
        univ.filter (fun i => touch Z i x) := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun h => h.2,fun hit => ⟨tiles_mem.mpr ⟨x,hx,hit⟩,hit⟩⟩
    rw [hits,e,hits]
  have label : labelSet Z d x ⊆ range (4*v+u+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (s.label_bound (sub hx) hp).1)
  rw [trim,hits_all,inter_eq_right.mpr label,label_count]
  obtain ⟨ix,_,jx⟩ := high_iff.mp (sub hx)
  have e := (counts h g ix).2.1
  omega

theorem Clean.rejected_card (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (same : together (flats d Q Z D) P) :
    ((candidates Z P u v).filter (rejected Z (flats d Q Z D) u v)).card ≤ 4+u*v := by
  have sub : (candidates Z P u v).filter (rejected Z (flats d Q Z D) u v) ⊆
      (tiles Z P ∩ tiles Z (flats d Q Z D)).disjSum (marked u v) := by
    intro i hi
    cases i <;> simp only [mem_filter,candidates,rejected,inl_mem_disjSum,
      inr_mem_disjSum,mem_inter] at hi ⊢
    · exact hi
    · exact hi.2
  have low := tiles_boundary (Z:=Z) same (fun _ hx => (s.flat_low h g hx).2)
  exact (card_le_card sub).trans (by rw [card_disjSum];exact Nat.add_le_add low marked_card)

def fee (Z : Fin n → Box) (d : ℕ) (P : Finset ℕ) (i : Fin n ⊕ ℕ) :=
  ∑ x ∈ P, if i∈(∅:Finset (Fin n)).disjSum (labelSet Z d x)
          then Circle.charge (side d) (x%side d) else 0

theorem fee_sum :
    (∑ i∈t,fee Z d P i) = ∑ x∈P,artificial Z d t x * Circle.charge (side d) (x%side d) := by
  unfold fee
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have e : t.filter (fun i => i∈(∅:Finset (Fin n)).disjSum (labelSet Z d x))
      = (∅:Finset (Fin n)).disjSum (t.toRight ∩ labelSet Z d x) := by
    ext i
    cases i <;> simp only [mem_filter,inl_mem_disjSum,inr_mem_disjSum,mem_inter,
      mem_toRight]
    simp
  rw [← sum_filter,e,sum_const,smul_eq_mul,card_disjSum,card_empty,zero_add]
  rfl

theorem fee_bound (safe : ∀ i∈t, ¬rejected Z F u v i) :
    (∑ i∈t,fee Z d P i) ≤ ∑ x∈P,capacity Z d u v x := by
  rw [fee_sum]
  refine sum_le_sum fun x _ => Nat.mul_le_mul_right _ (card_le_card ?_)
  intro p hp
  obtain ⟨chosen,live⟩ := mem_inter.mp hp
  exact mem_sdiff.mpr ⟨live,fun bad => safe _ (mem_toRight.mp chosen) (inr_mem_disjSum.mpr bad)⟩

theorem Clean.convex (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (sub : P⊆highs d Q Z D) (same : together (flats d Q Z D) P)
    (i : Fin n ⊕ ℕ) (hx : x∈P) (hy : y∈P) (hz : z∈P)
    (xy : x≤y) (yz : y≤z) (left : occurs Z d i x) (right : occurs Z d i z) :
    occurs Z d i y := by
  cases i
  · exact touch_between xy yz left right
  · exact s.label_convex h g (sub hx) (sub hy) (sub hz) xy yz
      (same x hx z hz) left right

theorem Clean.price (s : Clean d Q Z u v m D) : 4+u*v < 11 := by
  have b := s.budget
  have pos := s.pos
  have small : u≤2 := by omega
  interval_cases u <;> omega

theorem Clean.one_block (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (sub : P⊆highs d Q Z D) (same : together (flats d Q Z D) P) :
    ∃ t⊆candidates Z P u v,
      (∀ x∈P, hits Z t.toLeft x + artificial Z d t x=1) ∧
      (∀ i∈t, ¬rejected Z (flats d Q Z D) u v i) ∧
      (7-u*v)*(∑ x∈P,artificial Z d t x * Circle.charge (side d) (x%side d)) ≤
        ∑ x∈P,capacity Z d u v x := by
  have low := s.rejected_card h g same
  obtain ⟨t,ts,ok,safe,cost⟩ := Cuts.cheap_avoiding (candidates Z P u v) P
    (occurs Z d) (rejected Z (flats d Q Z D) u v) (fee Z d P) 11
    (low.trans_lt s.price) (fun _ hx => s.total_occurs h g sub hx)
    (fun i _ _ hx _ hy _ hz => s.convex h g sub same i hx hy hz)
  refine ⟨t,ts,fun x hx => occurs_card.symm.trans (ok x hx),safe,?_⟩
  rw [← fee_sum]
  exact (Nat.mul_le_mul_right _ (by omega : 7-u*v ≤
    11-((candidates Z P u v).filter (rejected Z (flats d Q Z D) u v)).card)).trans
    (cost.trans (fee_bound (F:=flats d Q Z D) (fun _ hi => (mem_filter.mp hi).2)))

#print axioms Clean.total_occurs
#print axioms Clean.rejected_card
#print axioms fee_sum
#print axioms Clean.one_block
end PalletLoading.Central.Columns
