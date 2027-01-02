import Direct.SectionSpliceList
import Direct.SectionSpliceTrace
import Direct.SectionSpliceWords

/-!
# A deterministic single-anchor list

The sample is chosen before the target. Only labels from the target and
the input coordinate order enter the search. The resulting list covers
all private switches containing the anchor. Its size bound uses the density
of the anchor event. The extension count also includes rejected proposals.
-/

open Finset UniformBarrier Direct.Repetition.Cut
namespace Direct.Section.Splice

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    {W : J → Input (I ⊕ I)} {d p q : ℕ} {order : List I} {E : Event I}

theorem extension_bound (h : Universal W (6*d)) (c : Certified E (d+d))
    (all : order.toFinset = univ) (yes : ∃ x, E x = true)
    (dense : p * 2 ^ Fintype.card I ≤ q * (Price.solutions E).card) (k : ℕ) :
    (Price.scan card k (proper W order E)).2 * p ≤ Fintype.card I * (2^k * q) := by
  have fresh : (proper W order E).Nodup := List.nodup_dedup _
  have fac := table_factors (h.exact c) all
  have eq := proper_eq h c all yes
  have count : (proper W order E).length ≤ Fintype.card I := by
    rw [← List.toFinset_card_of_nodup fresh, eq]
    exact (card_filter_le _ _).trans (card_image_le.trans card_univ.le)
  obtain ⟨result, cost⟩ := Price.scan_spec card k fresh
  rw [result, eq] at cost
  exact (Nat.mul_le_mul_right p cost).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul count (Price.retained_bound fac dense k))

variable [LinearOrder J]

structure Anchor (W : J → Input (I ⊕ I)) (order : List I) (f : Event I) (i : I) (b : ℕ) :
    Prop where
  factors : Factors (edge f i) (lookup (table (sampled W (edge f i)) order))
  masks : (transcript (sampled W (edge f i)) order).length ≤
    (Fintype.card I - 1) * order.length^2
  shape : ∀ B ∈ candidates W order f i b, B.Nonempty ∧ B.card ≤ b
  covers : ∀ B, Switch f B → i ∈ B → (∀ j ∈ B, Essential f j) → B.card ≤ b →
    B ∈ candidates W order f i b
  size : ∀ p q, p * 2 ^ Fintype.card I ≤ q * (Price.solutions (edge f i)).card →
    (candidates W order f i b).card * p ≤ 2 ^ (b-1) * q
  extensions : Essential f i → ∀ p q,
    p * 2 ^ Fintype.card I ≤ q * (Price.solutions (edge f i)).card →
    (Price.scan card (b-1) (proper W order (edge f i))).2 * p ≤
      Fintype.card I * (2 ^ (b-1) * q)

theorem Universal.anchor (h : Universal W (6*d)) (all : order.toFinset = univ)
    {f : Event I} (c : Certified f d) (i : I) (b : ℕ) : Anchor W order f i b where
  factors := table_factors (h.exact (c.edge i)) all
  masks := transcript_length _ _
  shape _ := candidates_size
  covers _ := mem_candidates h c all
  size _ _ dense := candidates_bound h c all dense b
  extensions yes _ _ dense := extension_bound h (c.edge i) all yes dense (b-1)

/-- A family of size polynomial in the number of coordinates times
`2^(12*d)` works for all comparison trees of depth at most `d`.
The tree appears in the proof of correctness through its evaluation function. -/
theorem deterministic (I : Type) [DecidableEq I] [Fintype I] (d : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) ≤
      (2 * max 1 ((Fintype.card (I ⊕ I) : ℚ) / (1 / 2^(6*d+1))))^2 ∧
      ∃ W : Fin n → Input (I ⊕ I), Universal W (6*d) ∧
        ∀ order : List I, order.toFinset = univ →
        ∀ t : DT I, depth t ≤ d → ∀ i b, Anchor W order t.run i b := by
  obtain ⟨n, pos, bound, W, h⟩ := exists_universal (I ⊕ I) (6*d)
  exact ⟨n, pos, bound, W, h,
    fun _ all t size => h.anchor all ((cert_run t).weaken size)⟩

end Direct.Section.Splice
