import Direct.RepeatFlow
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Existence of a balanced transport

A compact box allows exactly the downward edges. Intersecting it with
the row equations gives a compact feasible set containing the diagonal
transport. At a minimum, moving a little mass within one row cannot
decrease the sum of squares. This forces the balance certificate.
-/

open Finset
noncomputable section
namespace Direct.Repetition.Flow

variable {X : Type*} [Fintype X]

theorem continuous_energy : Continuous (energy (X := X)) := by
  have h (s u : X) : Continuous (fun f : X → X → ℝ => f s u) :=
    (continuous_apply u).comp (continuous_apply s)
  exact continuous_finset_sum _ fun u _ =>
    (continuous_finset_sum _ fun s _ => h s u).pow _

/-- Transfer an amount within one row, from column `u` to column `v`. -/
def relocate [DecidableEq X] (f : X → X → ℝ) (s u v : X) (d : ℝ) (x y : X) : ℝ :=
  f x y + if x = s then (if y = v then d else 0) - (if y = u then d else 0) else 0

theorem marginal_relocate [DecidableEq X] (f : X → X → ℝ) (s u v : X) (d : ℝ) (y : X) :
    marginal (relocate f s u v d) y =
      marginal f y + ((if y = v then d else 0) - (if y = u then d else 0)) := by
  simp [marginal, relocate, sum_add_distrib]

theorem energy_relocate [DecidableEq X] (f : X → X → ℝ) (s u v : X) (d : ℝ) (hne : u ≠ v) :
    energy (relocate f s u v d) - energy f =
      2 * d * (d - (marginal f u - marginal f v)) := by
  have h (x : X) : marginal (relocate f s u v d) x ^ 2 - marginal f x ^ 2 =
      (if x = u then (marginal f u - d) ^ 2 - marginal f u ^ 2 else 0) +
      (if x = v then (marginal f v + d) ^ 2 - marginal f v ^ 2 else 0) := by
    rw [marginal_relocate]
    by_cases hu : x = u
    · subst x
      simp [hne, sub_eq_add_neg]
    by_cases hv : x = v
    · subst x
      simp [hne.symm]
    simp [hu, hv]
  unfold energy
  rw [← sum_sub_distrib]
  simp only [h, sum_add_distrib, Fintype.sum_ite_eq']
  ring

variable [Preorder X] {w : X → ℝ} {f : X → X → ℝ}

theorem isCompact_transport (w : X → ℝ) : IsCompact {f | Transport w f} := by
  classical
  let cap (s u : X) := if u ≤ s then w s else 0
  have he : {f | Transport w f} = Set.Icc (fun _ _ => (0 : ℝ)) cap ∩
      {f : X → X → ℝ | (fun s => ∑ u, f s u) = w} := by
    apply Set.ext
    intro g
    change Transport w g ↔ ((∀ s u, 0 ≤ g s u) ∧ (∀ s u, g s u ≤ cap s u)) ∧
      (fun s => ∑ u, g s u) = w
    constructor
    · intro hg
      refine ⟨⟨hg.nonneg, ?_⟩, funext hg.row⟩
      intro s u
      unfold cap
      split
      · exact hg.le_weight s u
      · rename_i hn
        exact le_of_not_gt fun h => hn (hg.down h)
    · rintro ⟨⟨h0, hcap⟩, hrow⟩
      refine ⟨h0, ?_, congrFun hrow⟩
      intro s u hp
      by_contra hn
      exact not_le_of_gt hp (by simpa only [cap, if_neg hn] using hcap s u)
  have hc (s u : X) : Continuous (fun f : X → X → ℝ => f s u) :=
    (continuous_apply u).comp (continuous_apply s)
  rw [he]
  refine isCompact_Icc.inter_right (isClosed_eq ?_ continuous_const)
  exact continuous_pi fun s => continuous_finset_sum _ fun u _ => hc s u

theorem exists_minimizer (hw : ∀ s, 0 ≤ w s) :
    ∃ f, Transport w f ∧ ∀ g, Transport w g → energy f ≤ energy g := by
  classical
  have hn : {f | Transport w f}.Nonempty := by
    refine ⟨fun s u => if u = s then w s else 0, ?_⟩
    constructor
    · intro s u
      split
      · exact hw s
      · exact le_rfl
    · intro s u hp
      by_cases h : u = s
      · exact h.le
      · simp [h] at hp
    · intro s
      simp
  obtain ⟨g, hg, hm⟩ := (isCompact_transport w).exists_isMinOn hn continuous_energy.continuousOn
  exact ⟨g, hg, fun _ ht => isMinOn_iff.mp hm _ ht⟩

theorem Transport.relocate_valid [DecidableEq X] (hf : Transport w f)
    {s u v : X} {d : ℝ} (hv : v ≤ s) (hd : 0 ≤ d) (hdu : d ≤ f s u) :
    Transport w (relocate f s u v d) := by
  have hn (x y : X) : 0 ≤ if x = y then d else 0 := by
    split
    · exact hd
    · exact le_rfl
  constructor
  · intro x y
    by_cases hx : x = s
    · subst x
      rw [relocate, if_pos rfl]
      have hy : (if y = u then d else 0) ≤ f s y := by
        split
        · subst y
          exact hdu
        · exact hf.nonneg s y
      linarith only [hy, hn y v]
    · simpa only [relocate, if_neg hx, add_zero] using hf.nonneg x y
  · intro x y hp
    by_cases hx : x = s
    · subst x
      by_cases hy : y = v
      · exact hy.le.trans hv
      apply hf.down
      rw [relocate, if_pos rfl, if_neg hy] at hp
      linarith only [hp, hn y u]
    · apply hf.down
      simpa only [relocate, if_neg hx, add_zero] using hp
  · intro x
    by_cases hx : x = s <;> simp [relocate, hx, sum_add_distrib, sum_sub_distrib, hf.row]

/-- Every used edge reaches a destination of minimum load among the choices
available to its source. The move is strictly improving even for a tiny edge. -/
theorem Transport.min_on_edge (hf : Transport w f)
    (hm : ∀ g, Transport w g → energy f ≤ energy g)
    {s u v : X} (hu : 0 < f s u) (hv : v ≤ s) : marginal f u ≤ marginal f v := by
  classical
  by_contra! h
  have hne : u ≠ v := fun e => h.ne (congrArg (marginal f) e.symm)
  let d := min (f s u) ((marginal f u - marginal f v) / 2)
  have hd : 0 < d := lt_min hu (half_pos (sub_pos.mpr h))
  have hlt : d < marginal f u - marginal f v :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr h))
  have hmin := sub_nonneg.mpr (hm _ (hf.relocate_valid hv hd.le (min_le_left _ _)))
  rw [energy_relocate f s u v d hne] at hmin
  exact not_lt_of_ge hmin (mul_neg_of_pos_of_neg (mul_pos zero_lt_two hd) (sub_neg.mpr hlt))

/-- If a column is nonzero, a source reaching it can also reach everything
below it. Thus the edge test implies global antitonicity. -/
theorem Transport.balanced_of_minimal (hf : Transport w f)
    (hm : ∀ g, Transport w g → energy f ≤ energy g) : Balanced w f := by
  have ha : Antitone (marginal f) := by
    intro a b hab
    by_contra! hn
    have h0 (s : X) : f s b ≤ 0 := by
      apply le_of_not_gt
      intro hs
      exact not_le_of_gt hn (hf.min_on_edge hm hs (hab.trans (hf.down hs)))
    have hb : marginal f b ≤ 0 := sum_nonpos fun s _ => h0 s
    exact not_le_of_gt hn (hb.trans (hf.marginal_nonneg a))
  exact ⟨hf, ha, fun h => le_antisymm (hf.min_on_edge hm h le_rfl) (ha (hf.down h))⟩

theorem exists_balanced (hw : ∀ s, 0 ≤ w s) : ∃ f, Balanced w f := by
  obtain ⟨f, hf, hm⟩ := exists_minimizer hw
  exact ⟨f, hf.balanced_of_minimal hm⟩

/-- Existence and uniqueness of the output, without choosing a particular
transport matrix or requiring a bottom element. -/
theorem existsUnique_marginal (hw : ∀ s, 0 ≤ w s) :
    ∃! q : X → ℝ, ∃ f, Balanced w f ∧ marginal f = q := by
  obtain ⟨f, hf⟩ := exists_balanced hw
  refine ⟨marginal f, ⟨f, hf, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact hg.unique hf

end Direct.Repetition.Flow
