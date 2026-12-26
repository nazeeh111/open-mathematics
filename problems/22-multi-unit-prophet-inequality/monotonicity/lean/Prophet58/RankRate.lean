import Prophet58.RankWalk

/-! Evaluate the two moment budgets at the start of the word. -/
namespace Prophet58.Rank
noncomputable section
open Real Finset

variable {m h l : ℝ} {K : ℕ}
set_option maxHeartbeats 1200000

def excess (m : ℝ) (K : ℕ) := (K:ℝ) / ((m-1)^2-K)

theorem room (hm : 3 ≤ m) (hk : (K:ℝ) ≤ m) :
    0 < (m-1)^2-K ∧ m^2 ≤ 9*((m-1)^2-K) := by
  constructor
  · nlinarith only [hm,hk,sq_nonneg (m-3)]
  · nlinarith only [hm,hk,sq_nonneg (m-3)]

theorem inflation (hm : 3 ≤ m) (hk : (K:ℝ) ≤ m) :
    bank m m K ≤ m*(1+excess m K) := by
  have h := (room hm hk).1
  have a := disc_pos hm
  unfold disc at a
  have z := one_add_mul_le_pow (a := -(1/(m-1)^2)) (by linarith only [a]) K
  have p : 0 < (m-1)^2 := by nlinarith only [hm]
  have q : ((m-1)^2-K)/(m-1)^2 ≤ (disc m)^K := by
    rw [sub_div,div_self p.ne']
    unfold disc
    simpa only [mul_neg,← mul_div_assoc,mul_one,sub_eq_add_neg] using z
  refine (div_le_div_of_nonneg_left (by linarith only [hm] : 0 ≤ m)
    (div_pos h p) q).trans_eq ?_
  unfold excess
  field_simp

theorem risk_eq (hm : 3 ≤ m) (hk : (K:ℝ) ≤ m) (hl : 0 < l) (hh : 0 < h)
    (el : l^2 = K) (eh : h^2 = excess m K) :
    risk m m m 0 h l K ≤ l + m*h := by
  unfold risk
  rw [zero_add,sub_self]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity)]
    linarith only [el]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [inflation hm hk,congrArg (fun t => m*t) eh]

theorem rough (hm : 3 ≤ m) (hk : (K:ℝ) ≤ m) :
    m*√(excess m K) ≤ 3*√(K:ℝ) := by
  have e := room hm hk
  have h : 0 ≤ excess m K := div_nonneg (by positivity) e.1.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt h,sq_sqrt (Nat.cast_nonneg _),excess,← mul_div_assoc,
    div_le_iff₀ e.1]
  linarith only [mul_le_mul_of_nonneg_right e.2 (Nat.cast_nonneg (α:=ℝ) K)]

theorem start (hm : 3 ≤ m) (hk : (K:ℝ) ≤ m) (h₀ : 0 < K) :
    risk m m m 0 (√(excess m K)) (√(K:ℝ)) K ≤
    √(K:ℝ)+m*√(excess m K) := by
  have p : 0 < excess m K := div_pos (by positivity) (room hm hk).1
  exact risk_eq hm hk (by positivity) (by positivity)
    (sq_sqrt (by positivity)) (sq_sqrt p.le)

variable {M j : ℕ} {cap : ℝ} {t : Tree}

def tv (M : ℕ) (t : Tree) := avg t (fun u => distance M (law M t u)) / (2*M)

theorem explicit (hm : 3 ≤ M) (hj : 0 < j)
    (a : Legal M cap M M t) (u : Fits j M t) :
    tv M t ≤ (√((min j M:ℕ):ℝ)+M*√(excess M (min j M)))/(2*M) := by
  have pos : 0 < M := by omega
  have hr : (3:ℝ) ≤ M := by exact_mod_cast hm
  have b := (Nat.cast_le (α:=ℝ)).mpr (min_le_right j M)
  have h₀ : 0 < min j M := by omega
  have z : 0 < excess M (min j M) := div_pos (by positivity) (room hr b).1
  have w := estimate hm a u (root M) (Real.sqrt_pos.mpr z)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h₀ : (0:ℝ) < (min j M:ℕ)))
  rw [show energy M (fun _ => 0)=0 by simp [energy]] at w
  exact div_le_div_of_nonneg_right (w.trans (start hr b h₀)) (by positivity)

theorem unit (hm : 2 ≤ M) (a : Legal M cap M M t) : tv M t ≤ 1 := by
  have pos : 0 < M := by omega
  have e : avg t (fun u => distance M (law M t u)) ≤ avg t (fun _ => 2*(M:ℝ)) := by
    apply avg_compare a
    intro l z
    have y : State M 0 0 (law M t l) := normalized hm a (root M) z
    calc
      _ ≤ ∑ i ∈ Finset.range M, (law M t l i + 1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_le]
        constructor <;> linarith only [y.nonneg i]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
        have h := y.total
        unfold mass at h
        linarith only [h]
  rw [avg_const] at e
  unfold tv
  exact (div_le_one (by positivity)).mpr e

theorem uniform (hm : 2 ≤ M) (hj : 0 < j)
    (a : Legal M cap M M t) (u : Fits j M t) :
    tv M t ≤ 2*√((min j M:ℕ):ℝ)/M := by
  have pos : 0 < M := by omega
  have hk : (1:ℝ) ≤ (min j M:ℕ) := by exact_mod_cast (show 1 ≤ min j M by omega)
  by_cases b : 3 ≤ M
  · refine (explicit b hj a u).trans ?_
    have e := rough (by exact_mod_cast b : (3:ℝ) ≤ M)
      ((Nat.cast_le (α:=ℝ)).mpr (min_le_right j M))
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*M) (by positivity : (0:ℝ) < M)]
    linarith only [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) M)]
  have v : (M:ℝ) = 2 := by exact_mod_cast (show M=2 by omega)
  have z : (1:ℝ) ≤ √((min j M:ℕ):ℝ) := le_sqrt_of_sq_le (by simpa using hk)
  refine (unit hm a).trans ?_
  rw [le_div_iff₀ (by positivity : (0:ℝ) < M)]
  linarith only [v,z]

end
end Prophet58.Rank
