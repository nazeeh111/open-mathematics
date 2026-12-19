import WidthAverage
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Marking an extension of an antichain

This file operates on arbitrary finite partially ordered sets with
a chain for each participant. An incidence can be recorded either
as a member of a link or as a distinguished event in a larger
antichain. We prove this for general sums, then prove the disjoint
support budget without using a bound on link sizes.
-/
namespace IrvingLeather.WidthLinks
open Finset IrvingLeather.Prefix.Selected
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {α : Type} [PartialOrder α] [Fintype α] {n : ℕ}

def apart (A : Finset α) := ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

def level (j : ℕ) : Finset (Finset α) :=
  univ.filter fun A => apart A ∧ #A = j

def link (A : Finset α) : Finset α :=
  univ.filter fun x => ∀ y ∈ A, ¬x ≤ y ∧ ¬y ≤ x

lemma at_level {j : ℕ} {A : Finset α} : A ∈ level j ↔ apart A ∧ #A = j := by
  simp only [level,mem_filter,mem_univ,true_and]

lemma at_link {x : α} {A : Finset α} :
    x ∈ link A ↔ ∀ y ∈ A, ¬x ≤ y ∧ ¬y ≤ x := by
  simp only [link,mem_filter,mem_univ,true_and]

lemma outside {A : Finset α} {x : α} (h : x ∈ link A) : x ∉ A :=
  fun f => (at_link.mp h x f).1 le_rfl

lemma add {j : ℕ} {A : Finset α} {x : α} (f : A ∈ level j) (h : x ∈ link A) :
    insert x A ∈ level (j+1) := by
  obtain ⟨p,c⟩ := at_level.mp f
  refine at_level.mpr ⟨?_, by rw [card_insert_of_not_mem (outside h), c]⟩
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · rfl
  · exact False.elim ((at_link.mp h b hb').1 e)
  · exact False.elim ((at_link.mp h a ha').2 e)
  · exact p a ha' b hb' e

lemma remove {j : ℕ} {A : Finset α} {x : α} (f : A ∈ level (j+1)) (h : x ∈ A) :
    A.erase x ∈ level j ∧ x ∈ link (A.erase x) := by
  obtain ⟨p,c⟩ := at_level.mp f
  refine ⟨at_level.mpr ⟨?_, by rw [card_erase_of_mem h,c]; omega⟩,at_link.mpr ?_⟩
  · exact fun i hi l hl => p i (mem_of_mem_erase hi) l (mem_of_mem_erase hl)
  · intro y hy
    obtain ⟨ne,hy'⟩ := mem_erase.mp hy
    exact ⟨fun e => ne (p x h y hy' e).symm,fun e => ne (p y hy' x h e)⟩

theorem marked (j : ℕ) (g : Finset α → α → ℕ) :
    (∑ B ∈ level j, ∑ x ∈ link B, g B x) =
    ∑ A ∈ level (α:=α) (j+1), ∑ x ∈ A, g (A.erase x) x := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩)
    (fun b _ => ⟨b.1.erase b.2,b.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨f,h⟩ := mem_sigma.mp ha
    exact mem_sigma.mpr ⟨add f h,mem_insert_self ..⟩
  · intro b hb
    obtain ⟨f,h⟩ := mem_sigma.mp hb
    exact mem_sigma.mpr (remove f h)
  · rintro ⟨B,x⟩ h
    simp [erase_insert (outside (mem_sigma.mp h).2)]
  · rintro ⟨A,x⟩ h
    simp [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨B,x⟩ h
    simp [erase_insert (outside (mem_sigma.mp h).2)]

abbrev size (α : Type) [PartialOrder α] [Fintype α] (j : ℕ) :=
  #(level (α:=α) j)

theorem degrees (j : ℕ) :
    (∑ B ∈ level (α:=α) j, #(link B)) = (j+1)*size α (j+1) := by
  have h := marked (α:=α) j (fun _ _ => 1)
  simp at h
  rw [h]
  calc
    _ = ∑ _A ∈ level (α:=α) (j+1), (j+1) :=
      sum_congr rfl (fun _ ha => (at_level.mp ha).2)
    _ = _ := by simp [size,mul_comm]

variable (wires : α → Finset (Fin n))
variable (serial : ∀ x y i, i ∈ wires x → i ∈ wires y → x ≤ y ∨ y ≤ x)

def past (B : Finset α) (x : α) :=
  ((link B).filter fun z => z ≤ x).biUnion wires

def massAt (B : Finset α) := ∑ x ∈ link B, #(past wires B x)

include serial in
theorem disjoint {A : Finset α} {x y : α} (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
    Disjoint (past wires (A.erase x) x) (past wires (A.erase y) y) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨z,f,g⟩ := mem_biUnion.mp hi
  obtain ⟨t,h,k⟩ := mem_biUnion.mp hj
  obtain ⟨f1,f2⟩ := mem_filter.mp f
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  rcases serial z t i g k with lt | gt
  · exact (at_link.mp f1 y (mem_erase.mpr ⟨ne.symm,hy⟩)).1 (lt.trans h2)
  · exact (at_link.mp h1 x (mem_erase.mpr ⟨ne,hx⟩)).1 (gt.trans f2)

include serial in
theorem budget (j : ℕ) :
    (∑ B ∈ level j, massAt wires B) ≤ n * size α (j+1) := by
  unfold massAt
  rw [marked]
  have per (A : Finset α) : (∑ x ∈ A, #(past wires (A.erase x) x)) ≤ n := by
    have h := (A.biUnion (fun x => past wires (A.erase x) x)).card_le_univ
    rw [card_biUnion,Fintype.card_fin] at h
    · exact h
    · intro x hx y hy ne
      exact disjoint wires serial hx hy ne
  exact (sum_le_sum (fun a _ => per a)).trans_eq (by simp [size,mul_comm])

include serial in
theorem first_ratio (j N : ℕ)
    (localBound : ∀ B ∈ level (α:=α) j,
      4 * #(link B)*(#(link B)+N) ≤ 3*N*massAt wires B) :
    4*(j+1)^2*size α (j+1) + 4*N*(j+1)*size α j ≤ 3*N*n*size α j
      ∨ size α (j+1) = 0 :=
  incidence (level j) (fun B => #(link B)) (massAt wires) N n (j+1) _
    localBound (degrees j) (budget wires serial j)

#print axioms marked
#print axioms degrees
#print axioms budget
#print axioms first_ratio
end
end IrvingLeather.WidthLinks
