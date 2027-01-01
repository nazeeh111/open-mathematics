import Direct.FitCode
import Direct.RepeatLedgerAccepted

/-!
# Grouping questions by the mass still available

Each step is assigned a number determined before its answer is read.
An entire group can be named using a single list, computed on the face
at the start of the group. No relative order within a group is needed.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fit
open Repetition Repetition.Cut Repetition.Prune

variable {I : Type} [DecidableEq I] [Fintype I] {F : Face I}
    {W : Face I → ℚ} {U : Face I → I → ℚ} {ok : Face I → I → Prop}
    {k b q : ℕ} {θ : ℚ}

/-- All conditions on one allowed extension. The test and the face pay
separate thresholds. -/
structure Moves (W : Face I → ℚ) (U : Face I → I → ℚ)
    (k : ℕ) (θ : ℚ) (ok : Face I → I → Prop) : Prop where
  positive : ∀ G, 0 < W G
  fresh : ∀ G i, ok G i → G i = none
  popular : ∀ G i, ok G i → W blank ≤ W G * 2^k
  strong : ∀ G i, ok G i → θ * W G ≤ U G i
  drop : ∀ G i, ok G i → ∀ a, W (pin G i a) ≤ W G
  mono : ∀ G H, Under G H → ∀ i, H i = none → U H i ≤ U G i

/- Phase p is the last scale b*p whose lower threshold is met. -/
omit [Fintype I] in
theorem phase_exists (h : Moves W U k θ ok)
    (qb : k ≤ b*q) (hq : 0 < q)
    (large : W blank ≤ W F * 2^k) (start : W F ≤ W blank) :
    ∃ p : Fin q, W F * 2^(b*p.val) ≤ W blank ∧
      W blank ≤ W F * 2^(b*p.val+b) ∧
      ∀ r : Fin q, W F * 2^(b*r.val) ≤ W blank → r ≤ p := by
  let A := univ.filter fun p : Fin q => W F * 2^(b*p.val) ≤ W blank
  have hn : A.Nonempty :=
    ⟨⟨0,hq⟩,mem_filter.mpr ⟨mem_univ _,by simpa using start⟩⟩
  let p := A.max' hn
  have last (r : Fin q) (e : W F * 2^(b*r.val) ≤ W blank) : r ≤ p :=
    le_max' A r (mem_filter.mpr ⟨mem_univ _,e⟩)
  refine ⟨p,(mem_filter.mp (max'_mem A hn)).2,?_,last⟩
  by_cases next : p.val + 1 < q
  · apply le_of_not_gt
    intro bad
    have le := last ⟨p.val+1,next⟩ (by simpa [Nat.mul_add] using le_of_lt bad)
    exact Nat.not_succ_le_self _ le
  have eq : p.val+1 = q := by omega
  rw [← eq, Nat.mul_add, Nat.mul_one] at qb
  exact large.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) qb)
    (h.positive F).le)

/-- Coordinates eligible for any move in the phase starting on G. -/
def pool (W : Face I → ℚ) (U : Face I → I → ℚ) (θ : ℚ) (b : ℕ)
    (G : Face I) : Finset I :=
  univ.filter fun i => θ * W G ≤ U G i * 2^b

omit [DecidableEq I] in
theorem pool_bound {A : ℚ} {m : ℕ} (ht : 0 < θ) (hm : A * 2^b ≤ m * θ)
    (pos : ∀ G, 0 < W G) (nn : ∀ G i, 0 ≤ U G i)
    (total : ∀ G, (∑ i, U G i) ≤ A * W G) (G : Face I) :
    (pool W U θ b G).card ≤ m := by
  let S := pool W U θ b G
  have sum : (∑ i ∈ S, U G i) ≤ A * W G :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => nn G i).trans (total G)
  apply (Nat.cast_le (α := ℚ)).mp
  apply le_of_mul_le_mul_right _ (mul_pos ht (pos G))
  calc
    (S.card : ℚ) * (θ * W G) = ∑ _i ∈ S, θ * W G := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, U G i * 2^b := sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
    _ = (∑ i ∈ S, U G i) * 2^b := (sum_mul _ _ _).symm
    _ ≤ A * W G * 2^b := mul_le_mul_of_nonneg_right sum (by positivity)
    _ = A * 2^b * W G := by ring
    _ ≤ m * θ * W G := mul_le_mul_of_nonneg_right hm (pos G).le
    _ = m * (θ * W G) := by ring

/-- Invariant along one arrival path. -/
structure Tagged (W : Face I → ℚ) (U : Face I → I → ℚ) (θ : ℚ) (b : ℕ)
    (F : Face I) (tag : I → Fin q) : Prop where
  start : W F ≤ W blank
  lower : ∀ i, F i ≠ none → W F * 2^(b*(tag i).val) ≤ W blank
  upper : ∀ r : Fin q, (∃ i, F i ≠ none ∧ r ≤ tag i) →
    W (before F tag r) * 2^(b*r.val) ≤ W blank
  found : ∀ i, F i ≠ none → i ∈ pool W U θ b (before F tag (tag i))

omit [Fintype I] in
theorem before_update {i : I} (free : F i = none) (p : Fin q)
    (tag : I → Fin q) (a : Bool) {r : Fin q} (le : r ≤ p) :
    before (pin F i a) (Function.update tag i p) r = before F tag r := by
  funext j
  by_cases eq : j = i
  · subst j
    simp [before,free,not_lt.mpr le]
  simp [before,pin,eq]

end Direct.Fit
