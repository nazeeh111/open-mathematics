import Direct.RepeatUnateFaces
import Direct.FitPruneBase

/-!
# A witness for a relative-error fit

We first remove questions below the influence threshold on the face of
the retained questions. The depth budget is charged even for a skipped
question. We then stop on faces of small mass, charging each stop to
a leaf of its discarded subtree. The final statement is `prune_witness`.
-/

open UniformBarrier
noncomputable section
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

variable {I : Type} [DecidableEq I] [Fintype I] {A F : Face I} {i : I}
  {s h : ℕ} {α τ c : ℚ} {ok : Face I → I → Prop}

omit [DecidableEq I] [Fintype I] in
private theorem prune_one_le_leaves (t : DT I) : 1 ≤ t.leaves := by
  induction t with
  | leaf => exact le_rfl
  | ask i l r il _ => exact il.trans (Nat.le_add_right _ _)

/-- A is the original path and F records only questions actually asked.
The first term pays for the discrepancy between these restrictions.
The other terms pay for truncation and future deletions. -/
private def influenceBudget (f : Input I → Bool) (α τ : ℚ) (A F : Face I)
    (t : DT I) (d : ℕ) : ℚ :=
  dist (rest f A) (rest f F) + unresolved t d + d * τ / 2 * weight f α F

private theorem influence_keep (f : Input I → Bool) (ha : 0 ≤ α) (ht : 0 ≤ τ)
    (a : A i = none) (e : F i = none) (l r : DT I) (d : ℕ) :
    influenceBudget f α τ (pin A i false) (pin F i false) l d +
      influenceBudget f α τ (pin A i true) (pin F i true) r d ≤
        2 * influenceBudget f α τ A F (.ask i l r) (d+1) := by
  have coeff : 0 ≤ (d : ℚ) * τ / 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) zero_le_two
  have avg := mul_le_mul_of_nonneg_left (weight_pin f α e) coeff
  have extra := mul_nonneg ht (weight_nonneg f ha F)
  simp only [influenceBudget, unresolved, Nat.cast_succ]
  linarith only [dist_pin f a e, avg, extra]

private theorem influence_skip (f : Input I → Bool) (a : A i = none)
    (fail : ¬ τ * weight f α F ≤ influence f F i) (l r : DT I) (d : ℕ) :
    influenceBudget f α τ (pin A i false) F l d +
      influenceBudget f α τ (pin A i true) F r d ≤
        2 * influenceBudget f α τ A F (.ask i l r) (d+1) := by
  have price := (min_le_right (influence f A i) _).trans (le_of_not_ge fail)
  simp only [influenceBudget, unresolved, Nat.cast_succ]
  linarith only [skip_loss (F := F) f a, price]

private theorem influence_aux (f : Input I → Bool) (ha : 0 ≤ α) (ht : 0 ≤ τ)
    (t : DT I) (A F : Face I) (d : ℕ) (fr : Fresh t A)
    (exact_on : ∀ x, Fits A x → t.run x = f x) (u : Under F A) :
    ∃ o, Fresh o F ∧ depth o ≤ d ∧ o.leaves ≤ t.leaves ∧
      Supported (fun G j => τ * weight f α G ≤ influence f G j) F o ∧
      error f F o ≤ influenceBudget f α τ A F t d := by
  induction t generalizing A F d with
  | leaf b =>
    refine ⟨.leaf b, True.intro, Nat.zero_le _, le_rfl, True.intro, ?_⟩
    have same : rest (Tree.leaf (I := I) b).run F = rest f A := by
      funext x
      exact exact_on _ (write_fits A x)
    rw [error, same, dist_symm, influenceBudget, unresolved, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) zero_le_two) (weight_nonneg f ha F))
  | ask i l r il ir =>
    cases d with
    | zero =>
      refine ⟨.leaf false, True.intro, le_rfl, prune_one_le_leaves _, True.intro, ?_⟩
      simp only [influenceBudget, unresolved, Nat.cast_zero, zero_mul, zero_div, add_zero]
      exact (dist_le_one _ _).trans (le_add_of_nonneg_left (dist_nonneg _ _))
    | succ d =>
      rw [Fresh] at fr
      obtain ⟨a, fl, fr⟩ := fr
      have e := u.free a
      obtain ⟨el, er⟩ := exact_children a exact_on
      by_cases pass : τ * weight f α F ≤ influence f F i
      · obtain ⟨v, fv, dv, lv, sv, ev⟩ := il _ _ d fl el (u.both i false)
        obtain ⟨w, fw, dw, lw, sw, ew⟩ := ir _ _ d fr er (u.both i true)
        refine ⟨.ask i v w, ⟨e, fv, fw⟩, Nat.succ_le_succ (max_le dv dw),
          Nat.add_le_add lv lw, ⟨pass, sv, sw⟩, ?_⟩
        have budget := (add_le_add ev ew).trans (influence_keep f ha ht a e l r d)
        rw [error_ask f e] at budget
        exact le_of_mul_le_mul_left budget zero_lt_two
      have budget := influence_skip f a pass l r d
      by_cases low : influenceBudget f α τ (pin A i false) F l d ≤
          influenceBudget f α τ A F (.ask i l r) (d+1)
      · obtain ⟨v, fv, dv, lv, sv, ev⟩ := il _ _ d fl el (u.drop a false)
        exact ⟨v, fv, Nat.le_succ_of_le dv, lv.trans (Nat.le_add_right _ _), sv, ev.trans low⟩
      obtain ⟨w, fw, dw, lw, sw, ew⟩ := ir _ _ d fr er (u.drop a true)
      exact ⟨w, fw, Nat.le_succ_of_le dw, lw.trans (Nat.le_add_left _ _), sw,
        ew.trans (by linarith only [budget, low])⟩

/-- The comparison tree may repeat coordinates. Suppress determined
queries first, then truncate and prune on the actual influence test. -/
theorem prune_influence (t : DT I) (h : ℕ) (ha : 0 ≤ α) (ht : 0 ≤ τ) :
    ∃ o, Fresh o blank ∧ depth o ≤ h ∧ o.leaves ≤ t.leaves ∧
      Supported (fun F i => τ * weight t.run α F ≤ influence t.run F i) blank o ∧
      dist t.run o.run ≤ (t.leaves : ℚ) / 2^h + h * τ / 2 * weight t.run α blank := by
  obtain ⟨o, fr, short, small, strong, err⟩ := influence_aux t.run ha ht (prune t blank)
    blank blank h (prune_fresh _ _) (fun _ hx => prune_run t hx) (Under.refl _)
  refine ⟨o, fr, short, small.trans (leaves_prune _ _), strong, ?_⟩
  simp only [error, influenceBudget, rest_blank, dist_self, zero_add] at err
  have cut := (unresolved_bound (prune t blank) h).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (leaves_prune t blank))
      (pow_nonneg zero_le_two _))
  exact err.trans (add_le_add cut le_rfl)

/-- Stop at the first low-mass face. The quantity b is the same
absolute mass threshold throughout the recursion. Conditional on F,
each stop costs at most b times the reciprocal probability of F. -/
theorem prune_mass (f : Input I → Bool) {b : ℚ} (ha : 0 ≤ α) (hb : 0 ≤ b)
    (allows : ∀ G j, G j = none → width G < h → b ≤ mass f α G →
      τ * weight f α G ≤ influence f G j → ok G j)
    (t : DT I) (F : Face I) (fr : Fresh t F) (short : width F + depth t ≤ h)
    (strong : Supported (fun G j => τ * weight f α G ≤ influence f G j) F t) :
    ∃ o, Fresh o F ∧ depth o ≤ depth t ∧ o.leaves ≤ t.leaves ∧ Supported ok F o ∧
      error f F o ≤ error f F t + t.leaves * b * 2^width F := by
  induction t generalizing F with
  | leaf y =>
    exact ⟨.leaf y, True.intro, le_rfl, le_rfl, True.intro,
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hb)
        (pow_nonneg zero_le_two _))⟩
  | ask i l r il ir =>
    by_cases pass : b ≤ mass f α F
    · rw [Fresh] at fr
      obtain ⟨e, fl, fr⟩ := fr
      rw [Supported] at strong
      obtain ⟨hi, sl, sr⟩ := strong
      rw [depth] at short
      have allowed := allows F i e (by omega) pass hi
      obtain ⟨v, fv, dv, lv, sv, ev⟩ := il _ fl (by rw [width_pin e]; omega) sl
      obtain ⟨w, fw, dw, lw, sw, ew⟩ := ir _ fr (by rw [width_pin e]; omega) sr
      refine ⟨.ask i v w, ⟨e, fv, fw⟩, Nat.succ_le_succ (max_le_max dv dw),
        Nat.add_le_add lv lw, ⟨allowed, sv, sw⟩, ?_⟩
      have pair := add_le_add ev ew
      rw [error_ask f e, add_add_add_comm, error_ask f e, width_pin e, width_pin e,
        pow_succ] at pair
      rw [Tree.leaves, Nat.cast_add]
      linarith only [pair]
    obtain ⟨y, best⟩ := exists_minority f F
    refine ⟨.leaf y, True.intro, Nat.zero_le _, prune_one_le_leaves _, True.intro, ?_⟩
    have loss : weight f α F ≤ b * 2^width F :=
      (div_le_iff₀ (pow_pos zero_lt_two _)).mp (le_of_not_ge pass)
    rw [best]
    refine (le_add_of_nonneg_right ha).trans (loss.trans ?_)
    refine le_trans ?_ (le_add_of_nonneg_left (dist_nonneg _ _))
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hb (Nat.one_le_cast.mpr (prune_one_le_leaves _)))
      (pow_nonneg zero_le_two _)

/-- The witness in (6). Admission is needed only at a free coordinate
before the depth cutoff, when both inequalities in (5) hold. -/
theorem prune_witness (t : DT I) (size : t.leaves ≤ s)
    (ha : 0 ≤ α) (ht : 0 ≤ τ) (hc : 0 ≤ c)
    (allows : ∀ F i, F i = none → width F < h →
      c * weight t.run α blank ≤ mass t.run α F →
      τ * weight t.run α F ≤ influence t.run F i → ok F i) :
    ∃ o, Fresh o blank ∧ depth o ≤ h ∧ o.leaves ≤ s ∧ Supported ok blank o ∧
      dist t.run o.run ≤ (s : ℚ) / 2^h + (h * τ / 2 + s * c) * weight t.run α blank := by
  obtain ⟨u, fr, short, small, strong, err⟩ := prune_influence t h ha ht
  have hb := mul_nonneg hc (weight_nonneg t.run ha blank)
  obtain ⟨o, fresh, dep, leaves, supp, stop⟩ := prune_mass t.run ha hb allows u blank fr
    (by rw [width_blank, zero_add]; exact short) strong
  refine ⟨o, fresh, dep.trans short, leaves.trans (small.trans size), supp, ?_⟩
  simp only [error, rest_blank, width_blank, pow_zero, mul_one] at stop
  have first := div_le_div_of_nonneg_right (Nat.cast_le.mpr size)
    (pow_nonneg (zero_le_two : (0 : ℚ) ≤ 2) h)
  have last := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small.trans size)) hb
  exact stop.trans ((add_le_add (err.trans (add_le_add first le_rfl)) last).trans_eq (by ring))

end Direct.Fit
