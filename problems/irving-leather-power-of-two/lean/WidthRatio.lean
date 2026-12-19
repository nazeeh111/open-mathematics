import Subword
import Mathlib.Data.Fintype.EquivFin

/-!
# The quadratic bound on consecutive antichain counts

We construct a chronology for every finite exchange order, replay the
link of each antichain, and combine the resulting support estimates.
-/
namespace IrvingLeather.WidthLinks
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {α : Type} [PartialOrder α] [Fintype α] {n : ℕ}

def stamp (x : α) : ℕ :=
  #{y | y ≤ x} * Fintype.card α + (Fintype.equivFin α x).val

lemma stamp_block (x y : α)
    (lt : #{z | z ≤ x} < #{z | z ≤ y}) : stamp x < stamp y := by
  unfold stamp
  have h := Nat.mul_le_mul_right (Fintype.card α) (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at h
  have i := (Fintype.equivFin α x).isLt
  omega

lemma stamp_order : StrictMono (stamp (α:=α)) := by
  intro x y h
  apply stamp_block
  apply card_lt_card
  constructor
  · exact fun a ha => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ha).2).trans h.le⟩
  · intro rev
    exact not_le_of_gt h ((mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ y,le_rfl⟩))).2)

lemma stamp_inj : Function.Injective (stamp (α:=α)) := by
  intro x y eq
  rcases lt_trichotomy #{z | z ≤ x} #{z | z ≤ y} with lt | he | gt
  · exact (ne_of_lt (stamp_block _ _ lt) eq).elim
  · unfold stamp at eq
    rw [he] at eq
    exact (Fintype.equivFin α).injective (Fin.ext (Nat.add_left_cancel eq))
  exact (ne_of_lt (stamp_block _ _ gt) eq.symm).elim

namespace Word
variable (H : Word α n)

omit [Fintype α] in
lemma apart_count {A : Finset α} (ha : apart A) :
    2*#A ≤ #(A.biUnion H.lines) := by
  have dis : Set.PairwiseDisjoint (A : Set α) H.lines := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro i ix iy
    rcases H.serial x y i ix iy with h | h
    · exact ne (ha x hx y hy h)
    · exact ne (ha y hy x hx h).symm
  rw [card_biUnion dis]
  have k : (∑ _x ∈ A, 2) ≤ ∑ x ∈ A, #(H.lines x) := sum_le_sum fun x _ => H.size x
  simpa [mul_comm] using k

lemma link_count {A : Finset α} (ha : apart A) :
    #((link A).biUnion H.lines) ≤ n-2*#A := by
  have dis : Disjoint ((link A).biUnion H.lines) (A.biUnion H.lines) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,hx,a⟩ := mem_biUnion.mp hi
    obtain ⟨y,hy,b⟩ := mem_biUnion.mp hj
    exact (H.serial x y i a b).elim (at_link.mp hx y hy).1 (at_link.mp hx y hy).2
  have h := (((link A).biUnion H.lines) ∪ (A.biUnion H.lines)).card_le_univ
  rw [card_union_of_disjoint dis,Fintype.card_fin] at h
  have k := H.apart_count ha
  omega

lemma contiguous_link (A : Finset α) : H.contiguous (link A) := by
  intro x hx y hy z _ _ _ _ xz zy
  refine at_link.mpr ?_
  intro v hv
  exact ⟨fun zv => (at_link.mp hx v hv).1 (xz.trans zv),
    fun vz => (at_link.mp hy v hv).2 (vz.trans zy)⟩

theorem local_support {A : Finset α} (h : apart A) :
    4*#(link A)*(#(link A)+(n-2*#A)) ≤ 3*(n-2*#A)*massAt H.lines A :=
  H.support_sum (link A) stamp stamp_order stamp_inj (H.contiguous_link A) _ (H.link_count h)

include H in
theorem ratio (j : ℕ) :
    4*(j+1)^2*WidthLinks.size α (j+1) ≤
      (n-2*j)*(3*n-4*(j+1))*WidthLinks.size α j := by
  have core := first_ratio H.lines H.serial j (n-2*j) (by
    intro A h
    rw [← (at_level.mp h).2]
    exact H.local_support (at_level.mp h).1)
  rcases core with h | e
  · by_cases small : 4*(j+1) ≤ 3*n
    · rw [Nat.mul_sub_left_distrib,Nat.sub_mul]
      apply Nat.le_sub_of_add_le
      linarith only [h]
    · have h' := Nat.mul_le_mul_left (n-2*j) (le_of_not_ge small)
      have k := Nat.mul_le_mul_right (WidthLinks.size α j) h'
      linarith only [h,k,Nat.zero_le ((n-2*j)*(3*n-4*(j+1))*WidthLinks.size α j)]
  · simp [e]

#print axioms local_support
#print axioms ratio
end Word
end
end IrvingLeather.WidthLinks
