import Direct.RepeatFilterUniform
import Mathlib.Data.Finset.Sort

/-! Exact search within a batch. At each node compare stopping with a
split on every remaining permitted coordinate. Both subproblems lose
one unit of depth and that coordinate. With rational weights all the
comparisons can be evaluated exactly. -/

open Finset
namespace Direct.Repetition.Filter

variable {I R K : Type} [LinearOrder K]

/-- Scan the candidates in a fixed order, including the option to stop. -/
def select (cost : Batch I → K) (f : I → Batch I) : List I → Batch I
  | [] => .stop
  | i :: is =>
      let rest := select cost f is
      if cost (f i) < cost rest then f i else rest

theorem select_spec (cost : Batch I → K) (f : I → Batch I) (is : List I) :
    (select cost f is = .stop ∨ ∃ i ∈ is, select cost f is = f i) ∧
    cost (select cost f is) ≤ cost .stop ∧
    ∀ i ∈ is, cost (select cost f is) ≤ cost (f i) := by
  induction is with
  | nil => simp [select]
  | cons i is ih =>
    obtain ⟨old, base, best⟩ := ih
    rw [select]
    split
    · rename_i h
      refine ⟨Or.inr ⟨i, List.mem_cons_self, rfl⟩, h.le.trans base, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_rfl
      · exact h.le.trans (best j hj)
    · rename_i h
      refine ⟨?_, base, ?_⟩
      · rcases old with stop | ⟨j, hj, eq⟩
        · exact Or.inl stop
        · exact Or.inr ⟨j, List.mem_cons_of_mem i hj, eq⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_of_not_gt h
        · exact best j hj

variable [LinearOrder I] [Field K]

def Legal (A : Finset I) (d : ℕ) (t : Batch I) :=
  t.Fresh ∧ t.depth ≤ d ∧ t.queries ⊆ A

theorem legal_stop (A : Finset I) (d : ℕ) : Legal A d .stop := by
  simp [Legal, Batch.Fresh, Batch.depth, Batch.queries]

theorem legal_ask {A : Finset I} {d : ℕ} {i : I} {l r : Batch I} :
    Legal A (d+1) (.ask i l r) ↔ i ∈ A ∧ Legal (A.erase i) d l ∧ Legal (A.erase i) d r := by
  simp only [Legal, Batch.Fresh, Batch.depth, Batch.queries, Nat.add_le_add_iff_right,
    max_le_iff, insert_subset_iff, union_subset_iff, subset_erase]
  constructor
  · rintro ⟨⟨al, ar, fl, fr⟩, ⟨dl, dr⟩, hi, ql, qr⟩
    exact ⟨hi, ⟨fl, dl, ql, al⟩, fr, dr, qr, ar⟩
  · rintro ⟨hi, ⟨fl, dl, ql, al⟩, fr, dr, qr, ar⟩
    exact ⟨⟨al, ar, fl, fr⟩, ⟨dl, dr⟩, hi, ql, qr⟩

/-- Only the two rows per index, their weights, the depth, the permitted
coordinates and the active indices enter the search. -/
def optimize (G : Rows I R) (w : R → K) : ℕ → Finset I → Finset R → Batch I
  | 0, _, _ => .stop
  | d+1, A, S =>
      select (score G w S) (fun i => .ask i
        (optimize G w d (A.erase i) (keep G S i false))
        (optimize G w d (A.erase i) (keep G S i true))) (A.sort (· ≤ ·))

variable [IsStrictOrderedRing K]

theorem optimize_spec (G : Rows I R) (w : R → K) (d : ℕ) (A : Finset I) (S : Finset R) :
    Legal A d (optimize G w d A S) ∧
    ∀ t, Legal A d t → score G w S (optimize G w d A S) ≤ score G w S t := by
  induction d generalizing A S with
  | zero =>
    rw [optimize]
    refine ⟨legal_stop _ _, ?_⟩
    intro t ht
    cases t with
    | stop => exact le_rfl
    | ask i l r =>
      have h := ht.2.1
      simp [Batch.depth] at h
  | succ d ih =>
    let f := fun i => Batch.ask i
      (optimize G w d (A.erase i) (keep G S i false))
      (optimize G w d (A.erase i) (keep G S i true))
    obtain ⟨chosen, base, best⟩ := select_spec (score G w S) f (A.sort (· ≤ ·))
    rw [optimize]
    constructor
    · rcases chosen with stop | ⟨i, hi, eq⟩
      · rw [stop]
        exact legal_stop _ _
      · rw [eq]
        exact legal_ask.mpr ⟨(mem_sort (· ≤ ·)).mp hi, (ih _ _).1, (ih _ _).1⟩
    · intro t ht
      cases t with
      | stop => exact base
      | ask i l r =>
        obtain ⟨hi, hl, hr⟩ := legal_ask.mp ht
        refine (best i ((mem_sort (· ≤ ·)).mpr hi)).trans ?_
        dsimp only [f]
        rw [score, score]
        exact div_le_div_of_nonneg_right
          (add_le_add ((ih _ _).2 l hl) ((ih _ _).2 r hr)) zero_le_two

variable [Fintype I]

theorem optimize_mean (G : Rows I R) (d : ℕ) (A : Finset I) (S : Finset R) :
    let u := optimize G (fun _ => (1 : K)) d A S
    Legal A d u ∧ ∀ t, Legal A d t → (meanPairs G S u : K) ≤ meanPairs G S t := by
  obtain ⟨ok, best⟩ := optimize_spec G (fun _ => (1 : K)) d A S
  refine ⟨ok, fun t ht => ?_⟩
  rw [meanPairs_eq G S _ ok.1, meanPairs_eq G S _ ht.1]
  exact best t ht

/-- Comparing the two attained minima. The restricted search needs no
input tree, including the unrestricted optimum used in the proof. -/
theorem minimum_increase (G : Rows I R) (S : Finset R) (pairs : S.Nonempty)
    {δ : K} (hδ : 0 < δ) {L : ℕ} (width : ∀ p ∈ S, ∀ b, (G p b).card ≤ L) (d : ℕ) :
    let m := (S.card : K)
    let A := allowed G (fun _ => (1 : K)) S (δ * m)
    let u := optimize G (fun _ => (1 : K)) d A S
    let v := optimize G (fun _ => (1 : K)) d univ S
    Legal A d u ∧ (A.card : K) ≤ 2 * L / δ ∧
      (meanPairs G S v : K) ≤ meanPairs G S u ∧
      meanPairs G S u ≤ meanPairs G S v + m * d * δ := by
  let A := allowed G (fun _ => (1 : K)) S (δ * S.card)
  obtain ⟨full, lower⟩ := optimize_mean (K := K) G d univ S
  obtain ⟨ok, upper⟩ := optimize_mean (K := K) G d A S
  obtain ⟨fresh, depth, queries, size, loss⟩ :=
    filter_uniform G S pairs hδ width _ full.1 full.2.1
  exact ⟨ok, size, lower _ ⟨ok.1, ok.2.1, subset_univ _⟩,
    (upper _ ⟨fresh, depth, queries⟩).trans loss⟩

end Direct.Repetition.Filter
