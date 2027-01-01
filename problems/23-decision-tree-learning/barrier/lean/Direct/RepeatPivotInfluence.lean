import Direct.RepeatPivot

/-!
# An integer total-influence bound

On a leaf fixing d distinct coordinates, summing 2^d over that leaf
costs at most one full cube. A linear lower bound for this exponential
gives the average number of distinct queries without logarithms or
real-valued entropy. The tree may repeat queries on a path.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Pivot

variable {I : Type} [DecidableEq I] [Fintype I]

theorem exponential_count (t : UniformBarrier.Tree I) (C : Finset (Input I))
    (S : Finset I) (hc : Cell C S) :
    (∑ x ∈ C, 2^(S ∪ t.tested x).card) ≤ t.leaves * Fintype.card (Input I) := by
  induction t generalizing C S with
  | leaf b =>
    simp only [UniformBarrier.Tree.tested,union_empty,UniformBarrier.Tree.leaves,one_mul,
      sum_const,nsmul_eq_mul]
    obtain empty|⟨x,hx⟩ := C.eq_empty_or_nonempty
    · simp [empty]
    exact pinned_bound C S x (fun y hy => (hc x hx y).mp hy)
  | ask i l r il ir =>
    have eq : (C.filter fun x => ¬x i = false) = C.filter fun x => x i = true := by
      ext x
      cases h : x i <;> simp [h]
    rw [← sum_filter_add_sum_filter_not C (fun x => x i = false),eq,
      UniformBarrier.Tree.leaves,Nat.add_mul]
    refine Nat.add_le_add (le_trans ?_ (il _ _ (hc.branch i false)))
      (le_trans ?_ (ir _ _ (hc.branch i true)))
    · refine le_of_eq (sum_congr rfl fun x hx => ?_)
      simp [UniformBarrier.Tree.tested,(mem_filter.mp hx).2,insert_union]
    refine le_of_eq (sum_congr rfl fun x hx => ?_)
    simp [UniformBarrier.Tree.tested,(mem_filter.mp hx).2,insert_union]

theorem linear_bound (d D : ℕ) : (d+1)*2^D ≤ D*2^D + 2^d := by
  by_cases small : d < D
  · exact (Nat.mul_le_mul_right _ small).trans (Nat.le_add_right _ _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
  rw [pow_add,Nat.add_assoc,Nat.add_mul,Nat.mul_comm (2^D) (2^k)]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)

theorem average_queries (t : UniformBarrier.Tree I) {D : ℕ} (cap : t.leaves ≤ 2^D) :
    (∑ x, (t.tested x).card) ≤ Fintype.card (Input I) * D := by
  have cell : Cell univ (∅ : Finset I) := by simp [Cell,Agrees]
  have exp : (∑ x, 2^(t.tested x).card) ≤ Fintype.card (Input I) * 2^D := by
    have count := (exponential_count t univ _ cell).trans (Nat.mul_le_mul_right _ cap)
    simpa only [empty_union,Nat.mul_comm (2^D)] using count
  have h : (∑ x, (t.tested x).card) * 2^D + Fintype.card (Input I) * 2^D ≤
      Fintype.card (Input I) * D * 2^D + Fintype.card (Input I) * 2^D := by
    calc
      _ = ∑ x, ((t.tested x).card+1)*2^D := by
        simp [Nat.add_mul,sum_add_distrib,sum_mul]
      _ ≤ ∑ x, (D*2^D + 2^(t.tested x).card) :=
        sum_le_sum fun x _ => linear_bound (t.tested x).card D
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← Nat.mul_assoc]
        exact Nat.add_le_add le_rfl exp
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h)
    (Nat.pow_pos (by decide : 0 < 2))

theorem pivot_tested (t : UniformBarrier.Tree I) (i : I) (x : Input I)
    (live : x ∈ pivots t.run i) : i ∈ t.tested x := by
  induction t with
  | leaf b => simp [pivots,UniformBarrier.Tree.run] at live
  | ask j l r il ir =>
    rw [UniformBarrier.Tree.tested]
    by_cases same : j = i
    · exact mem_insert.mpr (Or.inl same.symm)
    apply mem_insert_of_mem
    cases h : x j
    · simp only [Bool.false_eq_true,if_false]
      apply il
      simpa [pivots,UniformBarrier.Tree.run,endpoint,same,h] using live
    simp only [if_true]
    apply ir
    simpa [pivots,UniformBarrier.Tree.run,endpoint,same,h] using live

/-- Sum of the counts in every direction, in units of one cube word. -/
theorem total_influence (t : UniformBarrier.Tree I) {D : ℕ} (cap : t.leaves ≤ 2^D) :
    ∑ i, (pivots t.run i).card ≤ Fintype.card (Input I) * D := by
  calc
    _ = ∑ x : Input I, (univ.filter fun i => x ∈ pivots t.run i).card := by
      simp only [pivots,card_filter,mem_filter,mem_univ,true_and]
      rw [sum_comm]
    _ ≤ ∑ x, (t.tested x).card := sum_le_sum fun x _ =>
      card_le_card fun i hi => pivot_tested t i x (mem_filter.mp hi).2
    _ ≤ _ := average_queries t cap

end Direct.Repetition.Pivot
