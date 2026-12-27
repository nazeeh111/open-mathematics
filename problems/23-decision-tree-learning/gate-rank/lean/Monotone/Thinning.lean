import Monotone.Boundary
import Mathlib.Data.Finset.Powerset

/-! Trace enumeration and the late constraints in deterministic halving.
The current universe includes already selected vertices. Each rejected
vertex drops the size of a trace by at most one. -/

namespace CubeTree.Thinning
open Finset
variable {V : Type} [DecidableEq V]

def listed (pool : Finset (Finset V)) (marks : Finset V) (j : ℕ) :=
  pool.biUnion fun q => (q ∩ marks).powersetCard j

theorem capture {pool : Finset (Finset V)} {marks a q : Finset V} {j : ℕ}
    (inPool : q ∈ pool) (enlarge : a ⊆ q) (size : (a ∩ marks).card = j) :
    a ∩ marks ∈ listed pool marks j := by
  exact mem_biUnion.mpr ⟨q, inPool, mem_powersetCard.mpr
    ⟨inter_subset_inter enlarge (Subset.refl _),size⟩⟩

theorem length {pool : Finset (Finset V)} {marks : Finset V} {b j : ℕ}
    (bound : pool.card ≤ (2*b+j).choose b)
    (price : ∀ q ∈ pool, (q ∩ marks).card ≤ b+j) :
    (listed pool marks j).card ≤ (2*b+j).choose b * (b+j).choose b := by
  calc
    _ ≤ ∑ q ∈ pool, ((q ∩ marks).powersetCard j).card := card_biUnion_le
    _ ≤ ∑ _q ∈ pool, (b+j).choose j := by
      apply sum_le_sum
      intro q hq
      rw [card_powersetCard]
      exact Nat.choose_le_choose j (price q hq)
    _ = pool.card * (b+j).choose b := by
      have e := Nat.choose_symm (show j ≤ b+j by omega)
      rw [Nat.add_sub_cancel] at e
      simp only [sum_const, e]
      generalize pool.card = z
      induction z with
      | zero => simp
      | succ z ih => rw [succ_nsmul, ih, Nat.succ_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ bound

theorem crossing (v : ℕ → ℕ) (n J : ℕ)
    (first : J ≤ v 0) (last : v n < J)
    (drops : ∀ t < n, v t ≤ v (t+1) + 1) :
    ∃ t < n, v t = J := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : v n < J
    · obtain ⟨u,lt,eq⟩ := ih a (fun t ht => drops t (by omega))
      exact ⟨u,by omega,eq⟩
    · have := drops n (by omega)
      exact ⟨n,by omega,by omega⟩

theorem late {W : ℕ → Finset V} {n J y : ℕ}
    (pool : ℕ → Finset (Finset V))
    (shrink : ∀ i < n, W n ⊆ W i)
    (step : ∀ i < n, (W i \ W (i+1)).card ≤ 1)
    (a : Finset V) (high : J < (a ∩ W 0).card)
    (low : (a ∩ W n).card < y) (hy : y ≤ J)
    (cover : ∀ i < n, (a ∩ W i).card = J → ∃ q ∈ pool i, a ⊆ q) :
    ∃ i < n, 0 < i ∧ ∃ s ∈ listed (pool i) (W i) J, (s ∩ W n).card < y := by
  have drops : ∀ i < n, (a ∩ W i).card ≤ (a ∩ W (i+1)).card + 1 := by
    intro i hi
    have sub : a ∩ W i ⊆ (a ∩ W (i+1)) ∪ (W i \ W (i+1)) := by
      intro x hx
      obtain ⟨ha,hw⟩ := mem_inter.mp hx
      by_cases h : x ∈ W (i+1)
      · exact mem_union_left _ (mem_inter.mpr ⟨ha,h⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,h⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (step i hi) _))
  obtain ⟨i,hi,e⟩ := crossing (fun k => (a ∩ W k).card) n J high.le (lt_of_lt_of_le low hy) drops
  have ne : i ≠ 0 := by
    intro h
    subst i
    exact high.ne' e
  obtain ⟨q,hq,sub⟩ := cover i hi e
  refine ⟨i,hi,Nat.pos_of_ne_zero ne,a ∩ W i,capture hq sub e,?_⟩
  have equal : (a ∩ W i) ∩ W n = a ∩ W n := by
    rw [inter_assoc, inter_eq_right.mpr (shrink i hi)]
  rwa [equal]

/-- Potentials use a common denominator. The old cost can only
decrease when the cheaper branch is chosen. The new batch is added
after observing that choice. -/
theorem paid (v added : ℕ → ℕ) (n : ℕ)
    (step : ∀ t < n, ∃ a b, a+b = 2*v t ∧ v (t+1) = min a b + added t) :
    v n ≤ v 0 + ∑ t ∈ range n, added t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun t h => step t (by omega))
    obtain ⟨a,b,eq,price⟩ := step n (by omega)
    rw [sum_range_succ]
    omega

end CubeTree.Thinning
