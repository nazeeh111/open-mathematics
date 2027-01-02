import Direct.SectionFitCodes

/-!
# Transfer from a supported approximate comparison tree

The target size controls estimation. The comparison may have an entirely
different leaf budget. In this case estimation is paid once for each
of the two trees.
-/

open Finset UniformBarrier
namespace Direct.Section.Fit
open Direct.Fit Repetition Repetition.Cut Repetition.Prune

variable {I : Type} [Fintype I] [LinearOrder I] {n s d k : ℕ} {σ δ : ℚ}
    {L : List (Face I)} {W : Fin n → Input I} {F : Face I}

/-- The upper bound on the comparison cost only needs the represented
faces along that tree. -/
theorem score_upper (reg : Regular W σ) (t : DT I) (size : t.leaves ≤ s)
    (u : DT I) (mem : F ∈ faces L) (fr : Fresh u F)
    (pass : Supported (fun G i => allow (faces L) G i = true) F u) :
    Opt.score (cost W (answers (questions L W) t.run)) F u ≤
      error t.run F u + s * σ := by
  induction u generalizing F with
  | leaf b =>
    rw [Opt.score_leaf, cost_eq _ mem]
    exact sub_le_iff_le_add'.mp (abs_le.mp (reg.fee_le t size F b)).2
  | ask j l r il ir =>
    obtain ⟨a, hl, hr⟩ := fr
    obtain ⟨ok, pl, pr⟩ := pass
    have low := il (allow_iff.mp ok false) hl pl
    have high := ir (allow_iff.mp ok true) hr pr
    rw [Opt.score_ask]
    linarith only [low, high, error_ask t.run a l r]

/-- A supported comparison can be approximate and use a separate
budget k. The learner is given k, independently of the bound s. -/
theorem approximate (reg : Regular W σ) (t : DT I) (size : t.leaves ≤ s)
    (u : DT I) (fr : Fresh u blank) (dep : depth u ≤ d) (cap : u.leaves ≤ k)
    (pass : Supported (fun G i => allow (faces L) G i = true) blank u)
    (close : dist t.run u.run ≤ δ) :
    let o := learn L W d k t.run
    Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ k ∧ dist t.run o.run ≤ δ + 2 * (s * σ) := by
  let c := cost W (answers (questions L W) t.run)
  have pos : 1 ≤ k := Nat.le_trans (Optimize.leaves_pos u) cap
  obtain ⟨fresh, short, leaves, ok, best⟩ := Opt.solve_spec (allow (faces L)) c d pos
  have low := (estimates reg L t size).total _ (root_mem L) fresh ok
  have high := score_upper reg t size u (root_mem L) fr pass
  rw [error, rest_blank, rest_blank] at low high
  have le := low.trans (add_le_add (best u fr dep cap pass |>.trans high) le_rfl)
  refine ⟨fresh, short, leaves, le.trans ?_⟩
  linarith only [close]

private theorem true_estimates (U : Finset (Face I)) (f : Input I → Bool) :
    Estimates U f (fun G b => error f G (.leaf b)) 0 := by
  constructor
  · intro G _
    have both : error f G (.leaf false) + error f G (.leaf true) = 1 := by
      rw [error, error, Prune.dist, Prune.dist, ← avg_add, ← avg_const (I := I) 1]
      apply congrArg avg
      funext x
      change disagree (rest f G x) false + disagree (rest f G x) true = 1
      cases rest f G x <;> norm_num [disagree]
    by_cases h : error f G (.leaf false) ≤ 1/2
    · exact ⟨false, h⟩
    exact ⟨true, by linarith only [h, both]⟩
  · intro G _ b pure
    have same : rest f G = rest (Tree.leaf (I := I) b).run G :=
      funext fun x => pure _ (write_fits _ x)
    rw [error, same, Prune.dist_self]
  · intro G _ b
    exact le_add_of_nonneg_right le_rfl

/-- A comparison tree may itself make mistakes. Only its original
paths need descriptions. The target need not follow those paths. -/
theorem approximate_paths {E : Finset (Input I)} {θ : ℚ}
    (reg : Regular W σ) (t : DT I) (size : t.leaves ≤ s)
    (u : DT I) (fr : Fresh u blank) (cap : u.leaves ≤ k)
    (close : dist t.run u.run ≤ θ) (cover : Covers (faces L) E blank u d)
    (small : (E.card : ℚ) / Fintype.card (Input I) ≤ δ) :
    let o := learn L W d k t.run
    Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ k ∧
    dist t.run o.run ≤ θ + (δ + (k : ℚ) / 2^d / 4) + 2 * (s * σ) := by
  have est := true_estimates (faces L) u.run
  obtain ⟨v, feasible, cost⟩ := est.compare u (root_mem L) fr (fun _ _ => rfl) cover
  have err := est.total _ (root_mem L) feasible.fresh feasible.supported
  rw [error, rest_blank, rest_blank, add_zero] at err
  have loss := (dist_triangle t.run u.run v.run).trans
    (add_le_add close (err.trans (cost.trans (allowance_bound cap small d))))
  exact approximate reg t size v feasible.fresh feasible.short (feasible.size.trans cap)
    feasible.supported loss

end Direct.Section.Fit
