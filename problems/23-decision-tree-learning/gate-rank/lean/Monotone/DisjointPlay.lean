import Monotone.RowBudget

/-! The zero-preserving adversary for a disjoint union. The contract
gives local successor costs, including the remaining weight cap. -/
namespace CubeTree.DisjointPlay
open Finset Tree
variable {J I : Type}

/-- An answer that maximizes the remaining fee can always preserve
a possible zero if a forced one has value zero. -/
theorem reply {P : Bool → Prop} (v : Bool → ℕ)
    (live : ∃ b, P b) (one : ∀ b, ¬P b → v b = 0) :
    ∃ b, P b ∧ max (v false) (v true) ≤ v b := by
  by_cases l : P false
  · by_cases h : P true
    · rcases le_total (v false) (v true) with a|a
      · exact ⟨true,h,by omega⟩
      exact ⟨false,l,by omega⟩
    exact ⟨false,l,by rw [one _ h]; omega⟩
  have h : P true := by
    obtain ⟨b,h⟩ := live
    cases b
    · contradiction
    exact h
  exact ⟨true,h,by rw [one _ l]; omega⟩

variable [Fintype J] [DecidableEq J]

theorem change (v u : J → ℕ) (j : J) (c : ℕ)
    (others : ∀ k, k ≠ j → v k = u k)
    (pays : v j ≤ c+u j) : ∑ k, v k ≤ c+∑ k, u k := by
  have eq : ∑ k ∈ univ.erase j, v k = ∑ k ∈ univ.erase j, u k :=
    sum_congr rfl fun k h => others k (mem_erase.mp h).1
  rw [← add_sum_erase _ v (mem_univ j),← add_sum_erase _ u (mem_univ j)]
  omega

/-- The branch contract concerns only prefixes from which the OR
can still be zero. Impossible branches need no certificate. -/
def contract (cost : I → ℕ) : Tree I → (J → ℕ) → Prop
  | .leaf b, v => b = false ∧ ∀ j, v j = 0
  | .ask i a b, v =>
    ∃ (j : J) (next : Bool → J → ℕ) (possible : Bool → Prop),
      (∃ z, possible z) ∧ (∀ z, ¬possible z → next z j = 0) ∧
      (∀ z k, k ≠ j → v k = next z k) ∧
      v j ≤ cost i + max (next false j) (next true j) ∧
      (possible false → contract cost a (next false)) ∧
      (possible true → contract cost b (next true))

inductive ZeroPath (cost : I → ℕ) : Tree I → ℕ → Prop where
  | done : ZeroPath cost (.leaf false) 0
  | left {a b n i} : ZeroPath cost a n → ZeroPath cost (.ask i a b) (cost i+n)
  | right {a b n i} : ZeroPath cost b n → ZeroPath cost (.ask i a b) (cost i+n)

theorem total (cost : I → ℕ) (t : Tree I) (v : J → ℕ)
    (ok : contract cost t v) :
    ∃ n, ZeroPath cost t n ∧ ∑ j, v j ≤ n := by
  induction t generalizing v with
  | leaf b =>
    obtain ⟨rfl,h⟩ := ok
    exact ⟨0,.done,by simp [h]⟩
  | ask i a b l r =>
    obtain ⟨j,next,possible,live,one,others,act,left,right⟩ := ok
    obtain ⟨z,hz,high⟩ := reply (fun z => next z j) live one
    have paid := change v (next z) j (cost i) (others z)
      (act.trans (Nat.add_le_add_left high _))
    cases z
    · obtain ⟨n,f,le⟩ := l _ (left hz)
      exact ⟨_,.left f,paid.trans (Nat.add_le_add_left le _)⟩
    obtain ⟨n,f,le⟩ := r _ (right hz)
    exact ⟨_,.right f,paid.trans (Nat.add_le_add_left le _)⟩

omit [Fintype J] [DecidableEq J] in
/-- The search only needs to distinguish a bounded number of large
charges. Every subset of a feasible set is also feasible. -/
theorem large (A : Finset J) (d : J → ℕ) (L u : ℕ)
    (fit : ∑ i ∈ A, d i ≤ L) :
    (A.filter fun i => u ≤ d i).card * u ≤ L := by
  let H := A.filter fun i => u ≤ d i
  calc
    _ = ∑ _i ∈ H, u := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ ∑ i ∈ H, d i := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ A, d i := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ L := fit

end CubeTree.DisjointPlay
