import Barrier.Cube

/-! A deterministic grouping of small disjoint cores. -/

open Finset

namespace Direct.Bins

variable {P : Type} {j N : ℕ}

def load (F : Finset (Finset P)) (c : Finset P → Fin j) (k : Fin j) : ℕ :=
  ∑ S ∈ F, if c S = k then S.card else 0


theorem total_load (F : Finset (Finset P)) (c : Finset P → Fin j) :
    ∑ k, load F c k = ∑ S ∈ F, S.card := by
  unfold load
  rw [Finset.sum_comm]
  simp

/-- Place each set intact into a least-loaded class. -/
theorem balance (F : Finset (Finset P)) (hj : 0 < j)
    (capacity : (∑ S ∈ F, S.card) ≤ N)
    (small : ∀ S ∈ F, j*S.card ≤ N) :
    ∃ c : Finset P → Fin j, ∀ k, j * load F c k ≤ 2*N := by
  classical
  induction F using Finset.induction_on
  · exact ⟨fun _ => ⟨0,hj⟩, by simp [load]⟩
  rename_i S F hs ih
  have total : (∑ T ∈ F, T.card) ≤ N := (sum_le_sum_of_subset (subset_insert S F)).trans capacity
  obtain ⟨c,hc⟩ := ih total (fun T ht => small T (mem_insert_of_mem ht))
  obtain ⟨i,_,least⟩ := exists_min_image univ (load F c) ⟨⟨0,hj⟩,mem_univ _⟩
  have ok : j * load F c i ≤ N := by
    have h := sum_le_sum (s := univ) (f := fun _ => load F c i) (g := load F c) least
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, total_load] at h
    exact h.trans total
  let d := Function.update c S i
  refine ⟨d,fun k => ?_⟩
  have same : load F d k = load F c k := by
    apply sum_congr rfl
    intro T hT
    have ne : T ≠ S := fun e => hs (e ▸ hT)
    simp only [d, Function.update_of_ne ne]
  have eq : load (insert S F) d k = (if i = k then S.card else 0) + load F c k := by
    rw [← same, load, sum_insert hs]
    simp only [load, d, Function.update_self]
  rw [eq]
  by_cases he : i = k
  · subst k
    rw [if_pos rfl, Nat.mul_add, two_mul]
    exact Nat.add_le_add (small S (mem_insert_self _ _)) ok
  simpa [he] using hc k

/-- A coloring of coordinates, with none denoting unused positions.
All coordinates in one core are given the same nonempty color. -/
theorem colors [DecidableEq P] (U : Finset P) (F : Finset (Finset P)) (hj : 0 < j)
    (disj : (F : Set (Finset P)).PairwiseDisjoint id)
    (inc : ∀ S ∈ F, S ⊆ U)
    (small : ∀ S ∈ F, j*S.card ≤ U.card) :
    ∃ color : P → Option (Fin j),
      (∀ i, color i ≠ none ↔ i ∈ F.biUnion id) ∧
      (∀ S ∈ F, ∀ i ∈ S, ∀ k ∈ S, color i = color k) ∧
      ∀ a, j * (U.filter (fun i => color i = some a)).card ≤ 2*U.card := by
  classical
  have union : F.biUnion id ⊆ U := biUnion_subset.mpr inc
  have cap := card_le_card union
  rw [card_biUnion disj] at cap
  obtain ⟨c,hc⟩ := balance F hj cap small
  let seen := fun i => ∃ S ∈ F, i ∈ S
  let color := fun i => if h : seen i then some (c (Classical.choose h)) else none
  have constant : ∀ S ∈ F, ∀ i ∈ S, color i = some (c S) := by
    intro S hs i hi
    have h : seen i := ⟨S,hs,hi⟩
    have sel := Classical.choose_spec h
    have eq : Classical.choose h = S := by
      by_contra ne
      exact disjoint_left.mp (disj sel.1 hs ne) sel.2 hi
    simp only [color, dif_pos h, eq]
  refine ⟨color, ?_, ?_, ?_⟩
  · intro i
    by_cases h : seen i
    · have mem : i ∈ F.biUnion id := mem_biUnion.mpr h
      simp [color, h, mem]
    have out : i ∉ F.biUnion id := fun u => h (mem_biUnion.mp u)
    simp [color, h, out]
  · exact fun S hs i hi k hk => (constant S hs i hi).trans (constant S hs k hk).symm
  intro a
  let part := F.filter fun S => c S = a
  have sub : U.filter (fun i => color i = some a) ⊆ part.biUnion id := by
    intro i hi
    have hit := (mem_filter.mp hi).2
    have h : seen i := by
      by_contra miss
      simp [color, miss] at hit
    obtain ⟨S,hs,mem⟩ := h
    exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hs,Option.some.inj ((constant S hs i mem).symm.trans hit)⟩,mem⟩
  refine (Nat.mul_le_mul_left j ((card_le_card sub).trans card_biUnion_le)).trans ?_
  simpa [part, load, sum_filter] using hc a

end Direct.Bins
