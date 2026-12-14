import Prophet58.Empirical

/-!
Approximate the integrated quantile by equal-weight rewards.
The left grid value is set to zero even for a positive intercept.
The first atom then carries the missing mass.
-/

namespace Prophet58.Threshold.Maximizer
noncomputable section
open Set

variable {k m : ℕ} (A : Maximizer k m)

def node (n i : ℕ) : ℝ := if i = 0 then 0 else A.f ((i:ℝ)/(n+1:ℝ))

def step (n i : ℕ) : ℝ := ((n:ℝ)+1)*(A.node n (i+1) - A.node n i)

theorem step_upper (n i : ℕ) : A.node n i ≤ A.f ((i:ℝ)/(n+1:ℝ)) := by
  unfold node
  split
  · subst i
    simpa using A.nn
  · exact le_rfl

theorem step_nn (n i : ℕ) : 0 ≤ A.step n i := by
  have h : ((i:ℝ)/(n+1:ℝ)) ≤ ((↑(i+1:ℕ):ℝ)/(n+1:ℝ)) :=
    div_le_div_of_nonneg_right (by simp) (by positivity)
  have e : A.node n (i+1) = A.f ((↑(i+1:ℕ):ℝ)/(n+1:ℝ)) := if_neg (Nat.succ_ne_zero i)
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (((A.step_upper n i).trans (A.mono h)).trans_eq e.symm))

theorem step_mono (n : ℕ) : Antitone (A.step n) := by
  apply antitone_nat_of_succ_le
  intro i
  have h := A.concave ((i:ℝ)/(n+1:ℝ)) ((↑(i+1:ℕ):ℝ)/(n+1:ℝ))
    ((↑(i+2:ℕ):ℝ)/(n+1:ℝ)) (by push_cast; ring)
  unfold step
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have b : A.node n (i+1) = A.f ((↑(i+1:ℕ):ℝ)/(n+1:ℝ)) :=
    if_neg (Nat.succ_ne_zero i)
  rw [b]
  linarith only [h,A.step_upper n i,A.step_upper n (i+2)]

theorem total_step (n r : ℕ) :
    (∑ i ∈ Finset.range r, A.step n i) = ((n:ℝ)+1)*A.node n r := by
  induction r with
  | zero => simp [node]
  | succ r ih =>
    rw [Finset.sum_range_succ,ih,step]
    ring

theorem last_node (n : ℕ) : A.node n (n+1) = A.f 1 := by
  simp [node,div_self (show (n:ℝ)+1 ≠ 0 by positivity)]

def sample (n : ℕ) : Sample where
  atoms := A.step n
  nonneg := A.step_nn n
  sorted := A.step_mono n
  size := n+1
  nonempty := Nat.succ_pos n
  positive := by
    rw [total_step,last_node,Nat.cast_succ,mul_div_cancel_left₀ _ (by positivity)]
    exact A.nn.trans_lt A.strict

theorem sample_total (n r : ℕ) :
    (A.sample n).total r / (A.sample n).size = A.node n r := by
  change (∑ i ∈ Finset.range r, A.step n i) / (↑(n+1:ℕ):ℝ) = _
  rw [total_step,Nat.cast_succ,mul_div_cancel_left₀ _ (by positivity)]

theorem mean (n : ℕ) : Prophet58.mean (A.sample n).law = A.f 1 := by
  rw [Sample.mean_eq,sample_total]
  exact A.last_node n

theorem online_upper (n i j : ℕ) : online (A.sample n).law i j ≤ dp A.f i j := by
  induction i generalizing j with
  | zero => exact le_rfl
  | succ i ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      obtain ⟨r,hr,e⟩ := (A.sample n).bellman i j
      rw [e,sample_total]
      change A.node n r + mix ((r:ℝ)/↑(n+1:ℕ)) _ _ ≤ _
      rw [Nat.cast_succ]
      have h : (r:ℝ)/(n+1:ℝ) ∈ unit := by
        refine ⟨by positivity,(div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr ?_⟩
        rw [one_mul]
        exact_mod_cast (show r ≤ n+1 from hr)
      exact (add_le_add (A.step_upper n r)
        (mix_mono h.1 h.2 (ih j) (ih (j+1)))).trans (lower A.cont i j h)

theorem online_root (n : ℕ) :
    online (A.sample n).law (k+m+2) (k+1) ≤ 1 := by
  rw [show k+m+2 = k+1+(m+1) by omega]
  exact (A.online_upper n _ _).trans_eq A.root

end
end Prophet58.Threshold.Maximizer
