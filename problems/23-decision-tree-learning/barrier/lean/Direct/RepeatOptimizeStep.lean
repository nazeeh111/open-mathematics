import Direct.RepeatOptimizeChoice

/-!
# Optimality at a face

The two child budgets are upper bounds. Any competing split is covered
by allocating its actual left leaf count to the left child and all the
remaining budget to the right child. This proves optimality without
enumerating trees or assuming any particular pattern of leaf counts.
-/

open UniformBarrier
namespace Direct.Repetition.Optimize
open Cut

variable {I J : Type}

theorem leaves_pos (t : DT I) : 0 < t.leaves := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | ask i l r il _ => exact Nat.add_pos_left il _

variable [Fintype I] [DecidableEq I] [Fintype J]

/-- Legal subtrees on the current face with d levels and k leaves available. -/
structure Feasible (P : Problem I J) (F : Face I) (d k : ℕ) (t : DT I) : Prop where
  fresh : Fresh t F
  short : depth t ≤ d
  size : t.leaves ≤ k
  supported : Prune.Supported (Allowed P) F t

/-- The stored cost agrees with the score of the stored tree. -/
structure Valid (P : Problem I J) (F : Face I) (d k : ℕ) (e : Entry I) : Prop where
  feasible : Feasible P F d k e.tree
  price_eq : e.cost = Unate.score P.words P.labels F e.tree

structure Optimal (P : Problem I J) (F : Face I) (d k : ℕ) (e : Entry I) : Prop where
  valid : Valid P F d k e
  best : ∀ t, Feasible P F d k t → e.cost ≤ Unate.score P.words P.labels F t

variable {P : Problem I J} {F : Face I} {i : I} {b k d : ℕ}

theorem valid_stop (P : Problem I J) (F : Face I) (pos : 0 < k) :
    Valid P F d k (stop P F) := by
  obtain ⟨b, eq⟩ := (stop_spec P F).1
  rw [eq]
  exact ⟨⟨True.intro, Nat.zero_le d, pos, True.intro⟩, price_eq P F b⟩

theorem optimal_zero (P : Problem I J) (F : Face I) (pos : 0 < k) :
    Optimal P F 0 k (stop P F) := by
  refine ⟨valid_stop P F pos, fun t h => ?_⟩
  cases t with
  | leaf b => exact (stop_spec P F).2 b
  | ask i l r =>
    have impossible := h.short
    simp [depth] at impossible

theorem valid_branch {l r : Entry I} (pass : Allowed P F i) (hk : b ≤ k)
    (low : Valid P (pin F i false) d b l) (high : Valid P (pin F i true) d (k-b) r) :
    Valid P F (d+1) k (branch i l r) := by
  have hl := low.feasible
  have hr := high.feasible
  refine ⟨⟨⟨free_of_allowed P pass, hl.fresh, hr.fresh⟩,
    Nat.succ_le_succ (max_le hl.short hr.short),
    (Nat.add_le_add hl.size hr.size).trans_eq (Nat.add_sub_of_le hk),
    ⟨pass, hl.supported, hr.supported⟩⟩, ?_⟩
  change (l.cost + r.cost) / 2 = Unate.score P.words P.labels F (.ask i l.tree r.tree)
  rw [Unate.score, low.price_eq, high.price_eq]

theorem feasible_children {l r : DT I} (h : Feasible P F (d+1) k (.ask i l r)) :
    (i, l.leaves) ∈ options P F k ∧
    Feasible P (pin F i false) d l.leaves l ∧
    Feasible P (pin F i true) d (k-l.leaves) r := by
  obtain ⟨fr, short, size, pass⟩ := h
  rw [Fresh] at fr
  rw [depth, Nat.add_le_add_iff_right, max_le_iff] at short
  rw [UniformBarrier.Tree.leaves] at size
  rw [Prune.Supported] at pass
  have positive := leaves_pos r
  exact ⟨(mem_options P F).mpr ⟨pass.1, leaves_pos l, by omega⟩,
    ⟨fr.2.1, short.1, le_rfl, pass.2.1⟩, ⟨fr.2.2, short.2, by omega, pass.2.2⟩⟩

/-- Only the entries reached by admissible splits at positive, strictly
smaller budgets need to be optimal. -/
theorem optimal_step (child : Face I → ℕ → Entry I) (pos : 0 < k)
    (opt : ∀ i, Allowed P F i → ∀ bit n, 0 < n → n < k →
      Optimal P (pin F i bit) d n (child (pin F i bit) n)) :
    Optimal P F (d+1) k (step P F child k) := by
  obtain ⟨picked, base, best⟩ :=
    select_spec (stop P F) (splitEntry F child k) (options P F k)
  unfold step
  constructor
  · rcases picked with eq | ⟨⟨i, b⟩, mem, eq⟩
    · rw [eq]
      exact valid_stop P F pos
    obtain ⟨pass, hb, hk⟩ := (mem_options P F).mp mem
    rw [eq]
    exact valid_branch pass hk.le (opt i pass false b hb hk).valid
      (opt i pass true (k-b) (by omega) (by omega)).valid
  intro t h
  cases t with
  | leaf v => exact base.trans ((stop_spec P F).2 v)
  | ask i l r =>
    obtain ⟨mem, hl, hr⟩ := feasible_children h
    obtain ⟨pass, hb, hk⟩ := (mem_options P F).mp mem
    have low := (opt i pass false l.leaves hb hk).best l hl
    have high := (opt i pass true (k-l.leaves) (by omega) (by omega)).best r hr
    refine (best _ mem).trans ?_
    rw [Unate.score]
    exact div_le_div_of_nonneg_right (add_le_add low high) zero_le_two

end Direct.Repetition.Optimize
