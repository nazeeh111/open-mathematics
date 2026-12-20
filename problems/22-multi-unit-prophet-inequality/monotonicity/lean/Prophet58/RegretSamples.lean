import Prophet58.RegretLaw
import Prophet58.Sharp

/-! Concave increasing tests below the identity are approximated by bounded
equal-mass laws. This is the capped version of the integrated quantile approximation. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold

open Filter Topology

structure Profile where
  f : ℝ → ℝ
  cont : Continuous f
  mono : Monotone f
  nn : 0 ≤ f 0
  high : 0 < f 1
  cap : ∀ q ∈ unit, f q ≤ q
  concave : ∀ x y z, x+z=2*y → f x + f z ≤ 2*f y

namespace Profile
variable (A : Profile)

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
    exact A.high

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


theorem step_bound (n i : ℕ) : A.step n i ≤ 1 := by
  refine (A.step_mono n (Nat.zero_le i)).trans ?_
  have h : 1/((n:ℝ)+1) ∈ unit :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith)⟩
  simp only [step,node,zero_add,ite_true,Nat.cast_one,if_neg one_ne_zero,sub_zero]
  exact (mul_le_mul_of_nonneg_left (A.cap _ h) (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem sample_bounded (n : ℕ) : bounded (A.sample n).law := by
  change ∀ᵐ x ∂initial (A.step n) (n+1) (n+1), x ≤ 1
  rw [ae_iff,initial,Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp [Measure.dirac_apply,indicator,A.step_bound n i]

end Profile

end
end Prophet58.Regret
