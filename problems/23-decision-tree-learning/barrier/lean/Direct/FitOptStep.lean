import Direct.FitOptBase

/-!
# Optimality of one table entry

For any competing split, allocate the actual size of its left child to
the left and all remaining leaves to the right. This covers a competitor
that uses less than the full budget. Only admitted children with strictly
smaller positive budgets are needed for the comparison.
-/

namespace Direct.Fit.Opt
open Repetition Repetition.Cut
open Repetition.Optimize (Entry branch select_spec splitEntry leaves_pos)

variable {I : Type}

section
variable [DecidableEq I]

structure Feasible (ok : Face I → I → Bool) (F : Face I) (d k : ℕ) (t : DT I) : Prop where
  fresh : Fresh t F
  short : depth t ≤ d
  size : t.leaves ≤ k
  supported : Prune.Supported (fun G i => ok G i = true) F t

structure Valid (ok : Face I → I → Bool) (fee : Face I → Bool → ℚ)
    (F : Face I) (d k : ℕ) (e : Entry I) : Prop where
  feasible : Feasible ok F d k e.tree
  price_eq : e.cost = score fee F e.tree

structure Optimal (ok : Face I → I → Bool) (fee : Face I → Bool → ℚ)
    (F : Face I) (d k : ℕ) (e : Entry I) : Prop where
  valid : Valid ok fee F d k e
  best : ∀ t, Feasible ok F d k t → e.cost ≤ score fee F t

variable {ok : Face I → I → Bool} {fee : Face I → Bool → ℚ}
  {F : Face I} {i : I} {b k d : ℕ}

theorem valid_stop (pos : 0 < k) : Valid ok fee F d k (stop fee F) := by
  obtain ⟨b, eq⟩ := (stop_spec fee F).1
  rw [eq]
  exact ⟨⟨True.intro, Nat.zero_le d, pos, True.intro⟩, (score_leaf fee F b).symm⟩

theorem optimal_zero (pos : 0 < k) : Optimal ok fee F 0 k (stop fee F) := by
  refine ⟨valid_stop pos, fun t h => ?_⟩
  cases t with
  | leaf b =>
    rw [score_leaf]
    exact (stop_spec fee F).2 b
  | ask i l r =>
    have impossible := h.short
    simp [depth] at impossible

theorem valid_branch {l r : Entry I} (pass : Allowed ok F i) (hk : b ≤ k)
    (low : Valid ok fee (pin F i false) d b l)
    (high : Valid ok fee (pin F i true) d (k-b) r) :
    Valid ok fee F (d+1) k (branch i l r) := by
  have hl := low.feasible
  have hr := high.feasible
  refine ⟨⟨⟨pass.1, hl.fresh, hr.fresh⟩,
    Nat.succ_le_succ (max_le hl.short hr.short),
    (Nat.add_le_add hl.size hr.size).trans_eq (Nat.add_sub_of_le hk),
    ⟨pass.2, hl.supported, hr.supported⟩⟩, ?_⟩
  change (l.cost + r.cost) / 2 = score fee F (.ask i l.tree r.tree)
  rw [score_ask, low.price_eq, high.price_eq]

end

variable [Fintype I] [LinearOrder I] {ok : Face I → I → Bool} {fee : Face I → Bool → ℚ}
  {F : Face I} {i : I} {k d : ℕ}

theorem feasible_children {l r : DT I} (h : Feasible ok F (d+1) k (.ask i l r)) :
    (i, l.leaves) ∈ options ok F k ∧
    Feasible ok (pin F i false) d l.leaves l ∧
    Feasible ok (pin F i true) d (k-l.leaves) r := by
  obtain ⟨fr, short, size, pass⟩ := h
  rw [Fresh] at fr
  rw [depth, Nat.add_le_add_iff_right, max_le_iff] at short
  rw [UniformBarrier.Tree.leaves] at size
  rw [Prune.Supported] at pass
  have positive := leaves_pos r
  exact ⟨(mem_options ok).mpr ⟨⟨fr.1, pass.1⟩, leaves_pos l, by omega⟩,
    ⟨fr.2.1, short.1, le_rfl, pass.2.1⟩, ⟨fr.2.2, short.2, by omega, pass.2.2⟩⟩

theorem optimal_step (child : Face I → ℕ → Entry I) (pos : 0 < k)
    (opt : ∀ i, Allowed ok F i → ∀ bit n, 0 < n → n < k →
      Optimal ok fee (pin F i bit) d n (child (pin F i bit) n)) :
    Optimal ok fee F (d+1) k (step ok fee F child k) := by
  obtain ⟨picked, base, best⟩ :=
    select_spec (stop fee F) (splitEntry F child k) (options ok F k)
  unfold step
  constructor
  · rcases picked with eq | ⟨⟨i, b⟩, mem, eq⟩
    · rw [eq]
      exact valid_stop pos
    obtain ⟨pass, hb, hk⟩ := (mem_options ok).mp mem
    rw [eq]
    exact valid_branch pass hk.le (opt i pass false b hb hk).valid
      (opt i pass true (k-b) (by omega) (by omega)).valid
  intro t h
  cases t with
  | leaf v =>
    rw [score_leaf]
    exact base.trans ((stop_spec fee F).2 v)
  | ask i l r =>
    obtain ⟨mem, hl, hr⟩ := feasible_children h
    obtain ⟨pass, hb, hk⟩ := (mem_options ok).mp mem
    have low := (opt i pass false l.leaves hb hk).best l hl
    have high := (opt i pass true (k-l.leaves) (by omega) (by omega)).best r hr
    refine (best _ mem).trans ?_
    rw [score_ask]
    exact div_le_div_of_nonneg_right (add_le_add low high) zero_le_two

end Direct.Fit.Opt
