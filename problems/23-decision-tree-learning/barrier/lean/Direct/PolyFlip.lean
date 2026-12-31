import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Pairwise.Basic

/-! Finite differences after switching entire disjoint blocks of Boolean variables. -/

open Finset
namespace Direct.PolyFlip

variable {I J : Type} {d : ℕ} {p : (I → Bool) → ℝ}

/-- A finite sum of functions of at most `d` bits each. A monomial with its
coefficient is one such function. Different terms may have the same support. -/
def DegreeLE (d : ℕ) (p : (I → Bool) → ℝ) : Prop :=
  ∃ (T : Type) (s : Finset T) (q : T → (I → Bool) → ℝ),
    (∀ x, p x = ∑ t ∈ s, q t x) ∧
    ∀ t ∈ s, ∃ S : Finset I, S.card ≤ d ∧
      ∀ x y : I → Bool, (∀ k ∈ S, x k = y k) → q t x = q t y

/-- In particular, ordinary real multilinear polynomials meet the definition. -/
theorem of_multilinear (s : Finset (Finset I)) (c : Finset I → ℝ)
    (hs : ∀ S ∈ s, S.card ≤ d) :
    DegreeLE d (fun x => ∑ S ∈ s, c S * ∏ k ∈ S, if x k then (1 : ℝ) else 0) := by
  refine ⟨Finset I, s, fun S x => c S * ∏ k ∈ S, if x k then (1 : ℝ) else 0,
    fun _ => rfl, ?_⟩
  intro S hS
  refine ⟨S, hs S hS, ?_⟩
  intro x y h
  exact congrArg (c S * ·) (prod_congr rfl fun k hk => by rw [h k hk])

/-- If every block met the support, choosing one intersection point per
block would inject the selectors into the smaller support. -/
theorem missing_block {Q : Finset J} {B : J → Finset I} {S : Finset I}
    (hd : (Q : Set J).PairwiseDisjoint B) (small : S.card < Q.card) :
    ∃ i ∈ Q, Disjoint (B i) S := by
  by_contra h
  have hit (i : Q) : ∃ k : S, k.val ∈ B i.val := by
    have bad : ¬Disjoint (B i.val) S := fun e => h ⟨i.val, i.property, e⟩
    obtain ⟨k, hk, hs⟩ := not_disjoint_iff.mp bad
    exact ⟨⟨k, hs⟩, hk⟩
  let g (i : Q) : S := (hit i).choose
  apply not_le_of_gt small
  apply card_le_card_of_injective (f := g)
  intro i j e
  apply Subtype.ext
  by_contra hij
  have hi : (g i).val ∈ B i.val := (hit i).choose_spec
  rw [e] at hi
  exact disjoint_left.mp (hd i.property j.property hij) hi (hit j).choose_spec

/-- Pair subsets differing in a single irrelevant selector. -/
theorem cancel {Q : Finset J} {i : J} [DecidableEq J] (hi : i ∈ Q)
    (f : Finset J → ℝ) (free : ∀ Z, f (insert i Z) = f Z) :
    ∑ Z ∈ Q.powerset, (-1 : ℝ) ^ (Q.card - Z.card) * f Z = 0 := by
  obtain ⟨R, hr, e⟩ : ∃ R, i ∉ R ∧ Q = insert i R :=
    ⟨Q.erase i, not_mem_erase _ _, (insert_erase hi).symm⟩
  rw [e, sum_powerset_insert hr, ← sum_add_distrib]
  apply sum_eq_zero
  intro Z hZ
  have sub := mem_powerset.mp hZ
  have le := card_le_card sub
  have hz : i ∉ Z := fun h => hr (sub h)
  rw [card_insert_of_not_mem hr, card_insert_of_not_mem hz,
    show R.card + 1 - Z.card = R.card - Z.card + 1 by omega,
    show R.card + 1 - (Z.card + 1) = R.card - Z.card by omega,
    pow_succ, mul_neg_one, neg_mul, free Z, neg_add_cancel]

variable [DecidableEq I]

/-- Start at `y` and use `z` on the selected blocks. -/
def switch (B : J → Finset I) (y z : I → Bool) (Z : Finset J) : I → Bool :=
  fun k => if k ∈ Z.biUnion B then z k else y k

/-- The top mixed difference vanishes. Each summand can miss a different
block. Empty blocks and coincident settings need no separate hypotheses. -/
theorem alternating_zero (hp : DegreeLE d p) {Q : Finset J} {B : J → Finset I}
    (hd : (Q : Set J).PairwiseDisjoint B) (hcard : d < Q.card) (y z : I → Bool) :
    ∑ Z ∈ Q.powerset, (-1 : ℝ) ^ (Q.card - Z.card) * p (switch B y z Z) = 0 := by
  classical
  obtain ⟨T, s, q, heq, hs⟩ := hp
  simp only [heq, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro t ht
  obtain ⟨S, small, depends⟩ := hs t ht
  obtain ⟨i, hi, miss⟩ := missing_block hd (small.trans_lt hcard)
  apply cancel hi (fun Z => q t (switch B y z Z))
  intro Z
  apply depends
  intro k hk
  have out : k ∉ B i := fun h => disjoint_left.mp miss h hk
  simp [switch, biUnion_insert, out]

/-- Specialization to piles indexed by their sets of coordinates. -/
theorem piles_zero (hp : DegreeLE d p) {P : Finset (Finset I)}
    (hd : (P : Set (Finset I)).PairwiseDisjoint id) {Q : Finset (Finset I)}
    (hq : Q ⊆ P) (hcard : d < Q.card) (y z : I → Bool) :
    ∑ Z ∈ Q.powerset, (-1 : ℝ) ^ (Q.card - Z.card) *
      p (fun i => if i ∈ Z.biUnion id then z i else y i) = 0 := by
  have dis : (Q : Set (Finset I)).PairwiseDisjoint id := fun _ ha _ hb => hd (hq ha) (hq hb)
  exact alternating_zero hp dis hcard y z

end Direct.PolyFlip
