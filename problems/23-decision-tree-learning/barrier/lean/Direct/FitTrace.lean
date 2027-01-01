import Direct.FitPhase

/-! # A phase record for any reachable face -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fit
open Repetition Repetition.Cut Repetition.Prune

variable {I : Type} [DecidableEq I] [Fintype I] {F : Face I}
    {W : Face I → ℚ} {U : Face I → I → ℚ} {ok : Face I → I → Prop}
    {k b q : ℕ} {θ : ℚ} {tag : I → Fin q}

omit [DecidableEq I] in
theorem Tagged.upper_at (hist : Tagged W U θ b F tag) {p : Fin q}
    (bound : W F * 2^(b*p.val) ≤ W blank) {r : Fin q} (le : r ≤ p) (pos : 0 < W F) :
    W (before F tag r) * 2^(b*r.val) ≤ W blank := by
  by_cases occurs : ∃ i, F i ≠ none ∧ r ≤ tag i
  · exact hist.upper _ occurs
  have same : before F tag r = F := by
    funext j
    by_cases h : F j = none
    · simp [before,h]
    have lt : tag j < r := lt_of_not_ge (fun e => occurs ⟨j,h,e⟩)
    simp only [before,if_pos lt]
  rw [same]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left b (Fin.le_def.mp le))) pos.le).trans bound

theorem Tagged.in_pool (hist : Tagged W U θ b F tag)
    (h : Moves W U k θ ok) (ht : 0 < θ) {i : I} (use : ok F i) {p : Fin q}
    (lo : W F * 2^(b*p.val) ≤ W blank) (hi : W blank ≤ W F * 2^(b*p.val+b)) :
    i ∈ pool W U θ b (before F tag p) := by
  have prev : Under (before F tag p) F := by
    intro j v e
    simp only [before] at e
    split at e
    · exact e
    contradiction
  have close : W (before F tag p) ≤ W F * 2^b := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < 2^(b*p.val) by positivity)
    refine (hist.upper_at lo le_rfl (h.positive F)).trans (hi.trans ?_)
    rw [pow_add]
    apply le_of_eq
    ring
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  calc
    _ ≤ θ * (W F * 2^b) := mul_le_mul_of_nonneg_left close ht.le
    _ = θ * W F * 2^b := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((h.strong _ _ use).trans (h.mono _ _ prev _ (h.fresh _ _ use))) (by positivity)

theorem Tagged.next (hist : Tagged W U θ b F tag)
    (h : Moves W U k θ ok) (ht : 0 < θ) (qb : k ≤ b*q) (hq : 0 < q)
    {i : I} (use : ok F i) (a : Bool) :
    ∃ ts : I → Fin q, Tagged W U θ b (pin F i a) ts := by
  obtain ⟨p,lo,hi,last⟩ := phase_exists h qb hq (h.popular _ _ use) hist.start
  have free := h.fresh _ _ use
  have drop := h.drop _ _ use a
  let ts := Function.update tag i p
  have old (j : I) (mark : pin F i a j ≠ none) (ne : j ≠ i) : F j ≠ none := by
    simpa [pin,ne] using mark
  have order (j : I) (mark : pin F i a j ≠ none) :
      W F * 2^(b*(ts j).val) ≤ W blank := by
    by_cases ne : j = i
    · subst j
      simpa [ts] using lo
    simpa [ts,ne] using hist.lower j (old j mark ne)
  refine ⟨ts, drop.trans hist.start, ?_, ?_, ?_⟩
  · intro j mark
    exact (mul_le_mul_of_nonneg_right drop (by positivity)).trans (order j mark)
  · rintro r ⟨j,mark,rj⟩
    have le := rj.trans (last _ (order j mark))
    have eq : before (pin F i a) ts r = before F tag r := before_update free p tag a le
    rw [eq]
    exact hist.upper_at lo le (h.positive _)
  intro j mark
  have le := last _ (order j mark)
  have eq : before (pin F i a) ts (ts j) = before F tag (ts j) :=
    before_update free p tag a le
  rw [eq]
  by_cases ne : j = i
  · subst j
    simpa [ts] using hist.in_pool h ht use lo hi
  simpa [ts,ne] using hist.found j (old j mark ne)

theorem tag_reachable (h : Moves W U k θ ok) (ht : 0 < θ)
    (qb : k ≤ b*q) (hq : 0 < q) (arr : Ledger.Reachable ok F) :
    ∃ ts : I → Fin q, Tagged W U θ b F ts := by
  induction arr with
  | root =>
    refine ⟨fun _ => ⟨0,hq⟩, le_rfl, ?_, ?_, ?_⟩
    · intro j hne
      exact (hne rfl).elim
    · rintro _ ⟨i,hne,_⟩
      exact (hne rfl).elim
    · intro j hne
      exact (hne rfl).elim
  | step a _ use ih =>
    obtain ⟨ts,good⟩ := ih
    exact good.next h ht qb hq use a

end Direct.Fit
