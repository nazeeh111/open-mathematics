import Direct.RepeatFilter
import Mathlib.Data.Fintype.Pi

/-! For a path without repeated tests the recursive batch score equals the
uniform mean of the actual surviving mass. Pairing each word with the
word flipped at the root proves the equality without any independence
hypothesis on the two subtrees. -/

open Finset
namespace Direct.Repetition.Filter

variable {I R K : Type} [DecidableEq I]

/-- Follow the batch on one word, keeping the identities of the survivors. -/
def run (G : Rows I R) (x : I → Bool) : Finset R → Batch I → Finset R
  | S, .stop => S
  | S, .ask i l r =>
      if x i then run G x (keep G S i true) r else run G x (keep G S i false) l

def flip (i : I) : (I → Bool) ≃ (I → Bool) :=
  let f := fun (x : I → Bool) j => if j = i then !(x j) else x j
  have hf : Function.Involutive f := by
    intro x
    funext j
    by_cases h : j = i <;> simp [f, h]
  ⟨f, f, hf, hf⟩

theorem run_flip (G : Rows I R) (x : I → Bool) (S : Finset R) (t : Batch I)
    {i : I} (free : i ∉ t.queries) : run G (flip i x) S t = run G x S t := by
  induction t generalizing S with
  | stop => rfl
  | ask j l r il ir =>
    have ne : j ≠ i := fun h => free (mem_insert.mpr (Or.inl h.symm))
    have eq : flip i x j = x j := by simp [flip, ne]
    have hl : i ∉ l.queries := fun h => free (mem_insert_of_mem (mem_union_left _ h))
    have hr : i ∉ r.queries := fun h => free (mem_insert_of_mem (mem_union_right _ h))
    rw [run, run, eq, il _ hl, ir _ hr]

variable [Field K]

theorem flip_pair (G : Rows I R) (w : R → K) (S : Finset R) (i : I) (l r : Batch I)
    (hl : i ∉ l.queries) (hr : i ∉ r.queries) (x : I → Bool) :
    (∑ p ∈ run G x S (.ask i l r), w p) + (∑ p ∈ run G (flip i x) S (.ask i l r), w p) =
    (∑ p ∈ run G x (keep G S i false) l, w p) + ∑ p ∈ run G x (keep G S i true) r, w p := by
  have eq : flip i x i = !(x i) := by simp [flip]
  rw [run, run, eq, run_flip G x _ l hl, run_flip G x _ r hr]
  cases h : x i <;> simp [add_comm]

variable [Fintype I] [LinearOrder K] [IsStrictOrderedRing K]

/-- Average over the whole cube of free coordinates at the batch start. -/
theorem uniform_score (G : Rows I R) (w : R → K) (S : Finset R)
    (t : Batch I) (fresh : t.Fresh) :
    (∑ x : I → Bool, ∑ p ∈ run G x S t, w p) / (Fintype.card (I → Bool) : K) =
      score G w S t := by
  have positive : 0 < (Fintype.card (I → Bool) : K) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_eq_iff positive.ne').mpr
  induction t generalizing S with
  | stop => simp [run, score, nsmul_eq_mul, mul_comm]
  | ask i l r il ir =>
    rw [Batch.Fresh] at fresh
    obtain ⟨hl, hr, fl, fr⟩ := fresh
    have pair := sum_congr (s₁ := univ) rfl fun x _ => flip_pair G w S i l r hl hr x
    have same := Equiv.sum_comp (flip i)
      (fun x => ∑ p ∈ run G x S (.ask i l r), w p)
    rw [sum_add_distrib, sum_add_distrib, same, il _ fl, ir _ fr] at pair
    rw [score]
    linarith only [pair]

/-- Uniform average number of surviving pairs, allowing unequal leaf depths. -/
def meanPairs (G : Rows I R) (S : Finset R) (t : Batch I) : K :=
  (∑ x : I → Bool, ((run G x S t).card : K)) / Fintype.card (I → Bool)

theorem meanPairs_eq (G : Rows I R) (S : Finset R) (t : Batch I) (fresh : t.Fresh) :
    meanPairs G S t = score G (fun _ => (1 : K)) S t := by
  simpa [meanPairs, nsmul_eq_mul] using uniform_score G (fun _ => (1 : K)) S t fresh

/-- For unit weights the cutoff tests exactly the fraction of starting
pairs that mention the coordinate on at least one side. -/
theorem mem_allowed_fraction (G : Rows I R) (S : Finset R) (pairs : S.Nonempty)
    (δ : K) (i : I) :
    i ∈ allowed G (fun _ => (1 : K)) S (δ * S.card) ↔
      δ ≤ ((S.filter fun p => i ∈ guard G p).card : K) / S.card := by
  have h : 0 < (S.card : K) := Nat.cast_pos.mpr (card_pos.mpr pairs)
  rw [allowed, mem_filter, le_div_iff₀ h]
  simp [incidence, nsmul_eq_mul]

/-- With m actual pairs, one deterministic batch uses only coordinates
of incidence at least δm, keeps the path constraint and depth, and adds
at most m d δ to the uniform average number of surviving pairs. -/
theorem filter_uniform (G : Rows I R) (S : Finset R) (pairs : S.Nonempty)
    {δ : K} (hδ : 0 < δ) {L d : ℕ} (width : ∀ p ∈ S, ∀ b, (G p b).card ≤ L)
    (t : Batch I) (fresh : t.Fresh) (depth : t.depth ≤ d) :
    let m := (S.card : K)
    let A := allowed G (fun _ => (1 : K)) S (δ * m)
    let u := prune G (fun _ => (1 : K)) A S t
    u.Fresh ∧ u.depth ≤ d ∧ u.queries ⊆ A ∧ (A.card : K) ≤ 2 * L / δ ∧
      meanPairs G S u ≤ meanPairs G S t + m * d * δ := by
  have pos : 0 < ∑ _p ∈ S, (1 : K) := by
    simpa [nsmul_eq_mul] using (Nat.cast_pos (α := K)).mpr (card_pos.mpr pairs)
  have h := filter_batch G (fun _ => (1 : K)) (fun _ => zero_le_one) S pos hδ
    width t fresh depth
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  obtain ⟨fu, du, qu, bound, hu⟩ := h
  refine ⟨fu, du, qu, bound, ?_⟩
  rw [meanPairs_eq G S _ fu, meanPairs_eq G S _ fresh]
  exact hu

end Direct.Repetition.Filter
