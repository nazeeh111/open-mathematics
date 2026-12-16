import Direct.Blocks
import Direct.Counting

open Finset
open scoped BigOperators
open scoped Classical

namespace Direct.Count

variable {P B I : Type} [Fintype P] [DecidableEq P] [Fintype B] [Fintype I]
    [DecidableEq B] [DecidableEq I]

abbrev BlockPoints (B I P : Type) := B → I → P


/-- Except for at most one draw in 36, every large set has enough
occurrences. The union includes all subsets of P. -/
theorem frequent_count {a h : ℕ} [Nonempty P]
    (size : Fintype.card B * Fintype.card I = 8*a*h)
    (confidence : 36*2^(Fintype.card P) ≤ 2^(2*h)) :
    36 * (univ.filter fun x : BlockPoints B I P => ¬ Frequent x a h).card ≤
      Fintype.card (BlockPoints B I P) := by
  classical
  let fail := fun U : Finset P => univ.filter fun x : BlockPoints B I P =>
    Fintype.card P ≤ U.card*a ∧ (univ.filter fun i : B × I => x i.1 i.2 ∈ U).card < 2*h
  refine union_bound _ fail ?_ (Nat.pow_pos (by decide : 0 < 2) (n := 2*h)) (B := 1) ?_ ?_
  · intro x hx
    have f := (mem_filter.mp hx).2
    unfold Frequent at f
    push_neg at f
    obtain ⟨U,hU,low⟩ := f
    exact ⟨U,mem_filter.mpr ⟨mem_univ _,hU,low⟩⟩
  · simpa using confidence
  intro U
  rw [one_mul]
  by_cases large : Fintype.card P ≤ U.card*a
  · apply density (Equiv.curry B I P).symm U (fail U) Fintype.card_pos large (by simpa using size)
    exact fun z hz => (mem_filter.mp hz).2.2
  simp [fail,large]

omit [Fintype B] [DecidableEq B] [DecidableEq P] in
theorem color_cap {j Q : ℕ} (color : P → Option (Fin j))
    (choice : B → Fin Q → Option (Fin j)) (b : B)
    (load : ∀ k, j * (univ.filter fun i => color i = some k).card ≤ 2*Fintype.card P) :
    j * (univ.filter fun i => Admits color choice b i).card ≤
      Q * (2*Fintype.card P) := by
  let part := fun a => univ.filter fun i => color i ≠ none ∧ choice b a = color i
  have each : ∀ a, j * (part a).card ≤ 2 * Fintype.card P := by
    intro a
    cases hi : choice b a
    · simp [part,hi,eq_comm (a := none)]
    rename_i k
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (load k)
    exact fun i h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2.symm.trans hi⟩
  have union : univ.filter (fun i => Admits color choice b i) ⊆ univ.biUnion part := by
    intro i hi
    obtain ⟨_,ne,a,h⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,ne,h⟩⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card union).trans card_biUnion_le)).trans ?_
  rw [Finset.mul_sum]
  simpa using (sum_le_sum (s := univ) (fun a _ => each a))

abbrev Palette (P B I : Type) (j Q : ℕ) :=
  (P → Option (Fin j)) × (B → Fin Q → Option (Fin j)) × Finset (B × I)

def ColorCost (n g m j Q h : ℕ) : Prop :=
  36*((j+1)^n * (((j+1)^Q)^g * 2^m)) * (2*Q)^h ≤ j^h

/-- One family of bad draws per coloring, set of lists and subset
of hit positions. No independence of the eventual coloring is assumed. -/
theorem sparse_count [Nonempty P] {j Q h : ℕ} (hj : 0 < j)
    (cost : ColorCost (Fintype.card P) (Fintype.card B)
      (Fintype.card B * Fintype.card I) j Q h) :
    36 * (univ.filter fun x : BlockPoints B I P => ¬ Sparse x j Q h).card ≤
      Fintype.card (BlockPoints B I P) := by
  classical
  let fail := fun p : Palette P B I j Q => univ.filter fun x : BlockPoints B I P =>
    (∀ k, j*(univ.filter fun i => p.1 i = some k).card ≤ 2 * Fintype.card P) ∧
      p.2.2.card = h ∧ ∀ z ∈ p.2.2, Admits p.1 p.2.1 z.1 (x z.1 z.2)
  refine union_bound _ fail ?_ (Nat.pow_pos hj (n := h)) (B := (2*Q)^h) ?_ ?_
  · intro x hx
    have notSparse := (mem_filter.mp hx).2
    unfold Sparse at notSparse
    push_neg at notSparse
    obtain ⟨color,load,choice,large⟩ := notSparse
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq large
    exact ⟨(color,choice,S),mem_filter.mpr ⟨mem_univ _,load,sz,fun z hz => (mem_filter.mp (sub hz)).2⟩⟩
  · simpa only [Palette,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_finset,ColorCost] using cost
  intro p
  obtain empty | ⟨x,hx⟩ := (fail p).eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨_,load,sz,_⟩ := mem_filter.mp hx
  let letters := fun z : B × I => univ.filter fun i => Admits p.1 p.2.1 z.1 i
  rw [← sz]
  refine fraction (Equiv.curry B I P).symm _ p.2.2 letters hj ?_ ?_
  · exact fun z _ => (color_cap p.1 p.2.1 z.1 load).trans_eq (by ring)
  exact fun y hy z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.2.2 z hz⟩

end Direct.Count
