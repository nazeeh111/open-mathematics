import Monotone.Reserves
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Grouping cannot increase the sum over feasible sets.
X c is the family of fine groups in coarse group c. Some fine
groups may be entirely unmentioned. -/

namespace CubeTree.Reserve
open Finset

variable {I J : Type}

def cost (p : I → Nat) (A : Finset I) : Nat := ∏ i ∈ A, p i

def feasible [Fintype I] (w : I → Nat) (s : Nat) : Finset (Finset I) :=
  (univ : Finset I).powerset.filter (fun A => cost w A ≤ s)

def bill [Fintype I] (w q : I → Nat) (s : Nat) :=
  ∑ A ∈ feasible w s, cost q A

theorem ordered_cost (A : Finset I) (a b : I → Nat) (bound : ∀ i, a i ≤ b i) :
    cost a A ≤ cost b A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [cost]
  | @insert i A hi ih =>
    unfold cost at *
    rw [prod_insert hi,prod_insert hi]
    exact Nat.mul_le_mul (bound i) ih

variable [DecidableEq J]

theorem flatten (X : I → Finset J) (a : J → Nat) (A : Finset I)
    (separate : ∀ i k, i ≠ k → Disjoint (X i) (X k)) :
    cost a (A.biUnion X) = cost (fun i => cost a (X i)) A := by
  unfold cost
  exact prod_biUnion (fun i _ k _ h => separate i k h)

theorem recover (X : I → Finset J)
    (used : ∀ i, (X i).Nonempty)
    (separate : ∀ i k, i ≠ k → Disjoint (X i) (X k)) :
    Function.Injective (fun A : Finset I => A.biUnion X) := by
  have lift (A B : Finset I) (eq : A.biUnion X = B.biUnion X) : A ⊆ B := by
    intro i hi
    obtain ⟨j,hj⟩ := used i
    have m : j ∈ B.biUnion X := by
      rw [← eq]
      exact mem_biUnion.mpr ⟨i,hi,hj⟩
    obtain ⟨k,hk,hit⟩ := mem_biUnion.mp m
    by_cases e : i = k
    · exact e.symm ▸ hk
    · exact ((Finset.disjoint_left.mp (separate i k e)) hj hit).elim
  intro A B eq
  exact Finset.Subset.antisymm (lift A B eq) (lift B A eq.symm)

variable [Fintype I] [Fintype J]

theorem coarse_bill (X : I → Finset J) (used : ∀ i, (X i).Nonempty)
    (separate : ∀ i k, i ≠ k → Disjoint (X i) (X k))
    (W Q : I → Nat) (w q : J → Nat) (s : Nat)
    (res : ∀ i, cost w (X i) ≤ W i)
    (prices : ∀ i, Q i ≤ cost q (X i)) :
    bill W Q s ≤ bill w q s := by
  let f := fun A : Finset I => A.biUnion X
  have take : (feasible W s).image f ⊆ feasible w s := by
    intro Z h
    obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    dsimp [f]
    rw [flatten X w A separate]
    exact (ordered_cost _ _ _ res).trans (mem_filter.mp hA).2
  have cheap (A : Finset I) : cost Q A ≤ cost q (f A) := by
    dsimp [f]
    rw [flatten X q A separate]
    exact ordered_cost _ _ _ prices
  calc
    bill W Q s ≤ ∑ A ∈ feasible W s, cost q (f A) := sum_le_sum fun A _ => cheap A
    _ = ∑ Z ∈ (feasible W s).image f, cost q Z := by
      rw [sum_image (recover X used separate).injOn]
    _ ≤ bill w q s := sum_le_sum_of_subset take

end CubeTree.Reserve
