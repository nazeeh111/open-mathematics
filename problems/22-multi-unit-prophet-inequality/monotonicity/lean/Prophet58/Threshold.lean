import Prophet58.Payoff

/-!
Bellman replacement for the finite threshold-density dual.
The input may have either sign and need not be monotone.
The output table is monotone in both indices when some action has
a positive reward. Strict capacity slopes use a separate argument.
-/

namespace Prophet58.Threshold
noncomputable section
open Set

abbrev unit := Icc (0:ℝ) 1
abbrev Table := ℕ → ℕ → ℝ

def line (D : Table) (i j : ℕ) (q : ℝ) :=
  D (i+1) (j+1) - mix q (D i j) (D i (j+1))

def reward (f : ℝ → ℝ) (s r q : ℝ) := f q + mix q s r

def next (f : ℝ → ℝ) (s r : ℝ) := sSup (reward f s r '' unit)

def dp (f : ℝ → ℝ) : Table
  | 0, _ => 0
  | _+1, 0 => 0
  | i+1, j+1 => next f (dp f i j) (dp f i (j+1))

def Bounds (n k : ℕ) (f : ℝ → ℝ) (D : Table) : Prop :=
  (∀ i, D i 0 = 0) ∧ (∀ j, D 0 j = 0) ∧
    ∀ i, i < n → ∀ j, j < k → ∀ q ∈ unit, f q ≤ line D i j q

theorem time_zero (f : ℝ → ℝ) (j : ℕ) : dp f 0 j = 0 := rfl
theorem slot_zero (f : ℝ → ℝ) (i : ℕ) : dp f i 0 = 0 := by cases i <;> rfl

variable {f g : ℝ → ℝ} {a s r S R : ℝ} {D : Table} {n k : ℕ}

theorem attains (hf : Continuous f) (s r : ℝ) :
    ∃ q ∈ unit, next f s r = reward f s r q ∧
      ∀ t ∈ unit, reward f s r t ≤ next f s r := by
  have c : Continuous (reward f s r) := by unfold reward mix; fun_prop
  obtain ⟨q,hq,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    c.continuousOn
  have g : IsGreatest (reward f s r '' unit) (reward f s r q) := by
    refine ⟨mem_image_of_mem _ hq,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact h ht
  have e : next f s r = reward f s r q := g.csSup_eq
  exact ⟨q,hq,e,fun t ht => (h ht).trans_eq e.symm⟩

theorem at_most (hf : Continuous f) (s r : ℝ) {q : ℝ} (hq : q ∈ unit) :
    f q + mix q s r ≤ next f s r := by
  obtain ⟨_,_,_,b⟩ := attains hf s r
  exact b q hq

theorem next_mono (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ q ∈ unit, f q ≤ g q) (hs : s ≤ S) (hr : r ≤ R) :
    next f s r ≤ next g S R := by
  obtain ⟨q,hq,eq,_⟩ := attains hf s r
  rw [eq]
  exact (add_le_add (hfg _ hq) (mix_mono hq.1 hq.2 hs hr)).trans (at_most hg S R hq)

theorem lower (hf : Continuous f) (i j : ℕ) {q : ℝ} (hq : q ∈ unit) :
    f q + mix q (dp f i j) (dp f i (j+1)) ≤ dp f (i+1) (j+1) := by
  rw [dp]
  exact at_most hf _ _ hq

theorem self_bounds (hf : Continuous f) (n k : ℕ) : Bounds n k f (dp f) :=
  ⟨slot_zero _,time_zero _,fun i _ j _ _ h => le_sub_iff_add_le.mpr (lower hf i j h)⟩

theorem minimal (hf : Continuous f) (hd : Bounds n k f D)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ k) : dp f i j ≤ D i j := by
  induction i generalizing j with
  | zero => rw [time_zero,hd.2.1]
  | succ i ih =>
    cases j with
    | zero => rw [slot_zero,hd.1]
    | succ j =>
      obtain ⟨q,hq,eq,_⟩ := attains hf (dp f i j) (dp f i (j+1))
      rw [dp,eq]
      apply le_trans _ (le_sub_iff_add_le.mp (hd.2.2 i hi j hj q hq))
      exact add_le_add le_rfl (mix_mono hq.1 hq.2
        (ih (by omega) (by omega)) (ih (by omega) hj))

theorem nonnegative (hf : Continuous f) (ha : a ∈ unit) (h : 0 < f a)
    (i j : ℕ) : 0 ≤ dp f i j := by
  induction i generalizing j with
  | zero => rw [time_zero]
  | succ i ih =>
    cases j with
    | zero => rw [slot_zero]
    | succ j =>
      refine le_trans ?_ (lower hf i j ha)
      exact add_nonneg h.le (add_nonneg (mul_nonneg ha.1 (ih j))
        (mul_nonneg (sub_nonneg.mpr ha.2) (ih (j+1))))

theorem positive (hf : Continuous f) (ha : a ∈ unit) (h : 0 < f a)
    (i j : ℕ) : 0 < dp f (i+1) (j+1) := by
  refine lt_of_lt_of_le ?_ (lower hf i j ha)
  exact add_pos_of_pos_of_nonneg h (add_nonneg (mul_nonneg ha.1
    (nonnegative hf ha h _ _)) (mul_nonneg (sub_nonneg.mpr ha.2)
    (nonnegative hf ha h _ _)))

theorem time_mono (hf : Continuous f) (ha : a ∈ unit) (h : 0 < f a)
    (i j : ℕ) : dp f i j ≤ dp f (i+1) j := by
  induction i generalizing j with
  | zero => rw [time_zero]; exact nonnegative hf ha h _ _
  | succ i ih =>
    cases j with
    | zero => rw [slot_zero,slot_zero]
    | succ j =>
      conv_rhs => rw [dp]
      rw [dp]
      exact next_mono hf hf (fun _ _ => le_rfl) (ih _) (ih _)

theorem slot_mono (hf : Continuous f) (ha : a ∈ unit) (h : 0 < f a)
    (i j : ℕ) : dp f i j ≤ dp f i (j+1) := by
  induction i generalizing j with
  | zero => rw [time_zero,time_zero]
  | succ i ih =>
    cases j with
    | zero => rw [slot_zero]; exact nonnegative hf ha h _ _
    | succ j =>
      rw [dp]
      conv_rhs => rw [dp]
      exact next_mono hf hf (fun _ _ => le_rfl) (ih _) (ih _)

theorem box (hf : Continuous f) (ha : a ∈ unit) (h : 0 < f a)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ k) : dp f i j ∈ Icc 0 (dp f n k) := by
  have u : Monotone fun t => dp f t j := monotone_nat_of_le_succ fun t =>
    time_mono hf ha h t j
  have v : Monotone (dp f n) := monotone_nat_of_le_succ (slot_mono hf ha h n)
  exact ⟨nonnegative hf ha h _ _,(u hi).trans (v hj)⟩

theorem line_inc (hf : Continuous f) (ha : a ∈ unit) (h : 0 < f a)
    (i j : ℕ) : Monotone (line (dp f) i j) := by
  intro p q hpq
  unfold line mix
  linarith only [mul_nonneg (sub_nonneg.mpr hpq)
    (sub_nonneg.mpr (slot_mono hf ha h i j))]

theorem line_nn (hf : Continuous f) (ha : a ∈ unit) (h : 0 < f a)
    (i j : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ line (dp f) i j q := by
  refine le_trans ?_ (line_inc hf ha h i j hq)
  simpa [line,mix] using sub_nonneg.mpr (time_mono hf ha h i (j+1))

end
end Prophet58.Threshold
