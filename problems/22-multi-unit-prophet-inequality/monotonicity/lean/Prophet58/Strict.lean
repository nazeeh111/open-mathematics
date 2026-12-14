import Prophet58.Threshold

/-!
Strict separation of the constrained and forced parts of an optimal
threshold allocation. The slopes are those of the continuation table,
including the transition into an unconstrained row.
-/

namespace Prophet58.Threshold
noncomputable section
open Set

variable {f : ℝ → ℝ} {a : ℝ}

theorem enough (hf : Continuous f) (ha : a ∈ unit) (hm : ∀ q ∈ unit, f q ≤ f a)
    (i j : ℕ) (hij : i ≤ j) : dp f i j = i * f a := by
  induction i generalizing j with
  | zero => simp [time_zero]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have is := ih j (by omega)
      have ir := ih (j+1) (by omega)
      rw [dp,is,ir,Nat.cast_succ]
      obtain ⟨q,hq,eq,b⟩ := attains hf (i*f a) (i*f a)
      apply le_antisymm
      · rw [eq]
        unfold reward mix
        linarith only [hm q hq]
      · have u := b a ha
        unfold reward mix at u
        linarith only [u]

theorem strict_mix {q s t u v : ℝ} (hq : q ∈ unit) (hu : s < u) (hv : t < v) :
    mix q s t < mix q u v := by
  rcases lt_or_eq_of_le hq.1 with h | h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu h)
      (mul_le_mul_of_nonneg_left hv.le (sub_nonneg.mpr hq.2))
  rw [← h]
  simpa [mix] using hv

theorem strict_slot (hf : Continuous f) (ha : a ∈ unit) (hp : 0 < f a)
    (hm : ∀ q ∈ unit, f q ≤ f a) (h0 : f 0 < f a)
    {i j : ℕ} (hj : j < i) : dp f i j < dp f i (j+1) := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    cases j with
    | zero =>
      rw [slot_zero]
      exact positive hf ha hp i 0
    | succ j =>
      obtain ⟨q,hq,eq,_⟩ := attains hf (dp f i j) (dp f i (j+1))
      rw [dp,eq,reward]
      have u := ih (j := j) (by omega)
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l | l
      · exact lt_of_lt_of_le (add_lt_add_left
          (strict_mix hq u (ih l)) (f q)) (lower hf i (j+1) hq)
      · rw [enough hf ha hm (i+1) (j+1+1) (by omega),Nat.cast_succ]
        have v := enough hf ha hm i (j+1) l.ge
        rw [v] at u ⊢
        rcases lt_or_eq_of_le hq.1 with h | h
        · unfold mix
          linarith only [hm q hq,mul_lt_mul_of_pos_left u h]
        · rw [← h]
          unfold mix
          linarith only [h0]

theorem constant_forced (hf : Continuous f) (ha : a ∈ unit)
    (hm : ∀ q ∈ unit, f q ≤ f a) {i j : ℕ} (h : i ≤ j) (q : ℝ) :
    line (dp f) i j q = f a := by
  rw [line,enough hf ha hm _ _ (by omega),enough hf ha hm _ _ h,
      enough hf ha hm _ _ (by omega),Nat.cast_succ]
  unfold mix
  ring

theorem constrained_strict (hf : Continuous f) (ha : a ∈ unit) (hp : 0 < f a)
    (hm : ∀ q ∈ unit, f q ≤ f a) (h0 : f 0 < f a)
    {i j : ℕ} (h : j < i) : StrictMono (line (dp f) i j) := by
  intro q r hqr
  unfold line mix
  linarith only [mul_pos (sub_pos.mpr hqr) (sub_pos.mpr (strict_slot hf ha hp hm h0 h))]

theorem contact_cut (hf : Continuous f) (ha : a ∈ unit) (hp : 0 < f a)
    (hm : ∀ q ∈ unit, f q ≤ f a) (h0 : f 0 < f a) {i j : ℕ}
    (h : j < i) {q : ℝ} (hq : q ∈ unit) (hc : line (dp f) i j q = f q) :
    q ≤ a := by
  by_contra! hq'
  have u : f a ≤ line (dp f) i j a :=
    (self_bounds hf (i+1) (j+1)).2.2 i (Nat.lt_succ_self i) j (Nat.lt_succ_self j) a ha
  exact (not_le.mpr (constrained_strict hf ha hp hm h0 h hq'))
    (hc.le.trans ((hm q hq).trans u))

theorem cut_exists (hf : Continuous f) (ha : a ∈ unit)
    (h0 : f 0 < f a) :
    ∃ p ∈ unit, 0 < p ∧ f p = f a ∧ ∀ q ∈ unit, f q = f a → p ≤ q := by
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := 1)).inter_right
    (isClosed_eq hf (continuous_const (y := f a)))
  obtain ⟨p,⟨hp,he⟩,h⟩ := hk.exists_isMinOn ⟨a,ha,rfl⟩ (continuous_id.continuousOn)
  have eq : f p = f a := he
  have pp : 0 < p := lt_of_le_of_ne hp.1 (by rintro rfl; exact h0.ne eq)
  exact ⟨p,hp,pp,eq,fun q hq h' => h ⟨hq,h'⟩⟩

end
end Prophet58.Threshold
