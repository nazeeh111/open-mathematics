import Prophet58.EnvelopeLaw

/-! Elementary endpoint estimates for the capped Bernoulli count. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Beta Threshold

theorem cap_strict (k n : ℕ) (h : k < n) {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    capped x n k < n*x := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      rw [capped]
      positivity
    | succ k =>
      have t := ih k (Nat.lt_of_succ_lt_succ h)
      have u := (cap_range hx.le hu n (k+1)).2
      rw [capped,Nat.cast_succ]
      linarith only [mul_lt_mul_of_pos_left t hx,
        mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hu)]

theorem cap_slots {x : ℝ} (hx : x ∈ unit) (n k : ℕ) :
    capped x n k ≤ k := by
  induction n generalizing k with
  | zero =>
    rw [capped]
    positivity
  | succ n ih =>
    cases k with
    | zero => simp [capped]
    | succ k =>
      have u := ih (k+1)
      rw [Nat.cast_succ] at u
      rw [capped,Nat.cast_succ]
      linarith only [mul_le_mul_of_nonneg_left (ih k) hx.1,
        mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hx.2)]

theorem cap_time {x : ℝ} (hx : x ∈ unit) (k n : ℕ) :
    capped x n k ≤ capped x (n+1) k := by
  induction n generalizing k with
  | zero => exact (cap_range hx.1 hx.2 1 k).1
  | succ n ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      change x*(1+capped x n k)+(1-x)*capped x n (k+1) ≤
        x*(1+capped x (n+1) k)+(1-x)*capped x (n+1) (k+1)
      linarith only [mul_le_mul_of_nonneg_left (ih k) hx.1,
        mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr hx.2)]

theorem cap_longer {x : ℝ} (hx : x ∈ unit) (k : ℕ) {n N : ℕ} (h : n ≤ N) :
    capped x n k ≤ capped x N k :=
  monotone_nat_of_le_succ (fun t => cap_time hx k t) h

theorem cap_lower {x : ℝ} (hx : x ∈ unit) (n k : ℕ) :
    n*x*(1-(n:ℝ)*x) ≤ capped x n (k+1) := by
  induction n with
  | zero => simp [capped]
  | succ n ih =>
    have z := (cap_range hx.1 hx.2 n k).1
    rw [capped,Nat.cast_succ]
    have v := Nat.cast_nonneg (α:=ℝ) n
    have w := hx.1
    linarith only [mul_nonneg w z,
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx.2),
      sq_nonneg x,mul_nonneg v (sq_nonneg x),
      mul_nonneg (sq_nonneg ((n:ℝ)*x)) w]

theorem scaled_cap (k M : ℕ) {u s z : ℝ}
    (hu : u ∈ unit) (hs : s ∈ unit) (hz : 0 ≤ z) (e : (1+z)*u=s+z) :
    capped s (k+M+2) (k+1) + z*((k:ℝ)+1) ≤ (1+z)*capped u (k+M+2) (k+1) := by
  let f := fun x : ℝ => min x s
  let g := fun x : ℝ => min x u
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h₁ : Continuous (z • (fun x : ℝ => x)) := by
    simp only [Pi.smul_def,smul_eq_mul]
    fun_prop
  have h₂ : Continuous ((1+z) • g) := by
    simp only [Pi.smul_def,smul_eq_mul]
    exact continuous_const.mul hg
  have b : supply k M (f+z • (fun x : ℝ => x)) ≤ supply k M ((1+z) • g) := by
    refine supply_mono k M (hf.add h₁) h₂ ?_
    intro x hx
    simp only [f,g,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases le_total x u with t|t
    · rw [min_eq_left t]
      linarith only [min_le_left x s]
    rw [min_eq_right t,e]
    linarith only [min_le_right x s,mul_le_mul_of_nonneg_left hx.2 hz]
  rw [supply_add _ _ hf h₁,supply_mul,supply_mul,linear] at b
  unfold f g at b
  rw [capped_mass _ _ hs,capped_mass _ _ hu] at b
  exact b

end
end Prophet58.CurveTransfer
