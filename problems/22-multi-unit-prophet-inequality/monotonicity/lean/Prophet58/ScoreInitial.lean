import Prophet58.MomentComplete
import Prophet58.OneComplete
import Prophet58.PairComplete
import Prophet58.TrioComplete
import Prophet58.MeshData

/-! Simple lower bounds on the relative loss in a sparse sample.
Only the first three capacities invoke separate monotonicity results.
All reports on the arithmetic used here are checked within Lean. -/
namespace Prophet58.Score
noncomputable section
open Real Threshold
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem propagate {n j k : ℕ} (h : k ≤ j) (u : j ≤ n)
    (cmp : ∀ t, k ≤ t → IID.ratioInf k (t+1) < IID.ratioInf k t) :
    val k n ≤ val k j := by
  rw [←IID.original h,←IID.original (h.trans u)]
  induction n, u using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih => exact (cmp t (h.trans ht)).le.trans ih

theorem first_small {n : ℕ} (h : 3 ≤ n) : val 1 n ≤ 83/100 := by
  exact (propagate (by decide : 1 ≤ 3) h (fun _ => IID.one_decreasing)).trans
    (Mesh.Check.case3.2.trans (by norm_num [Mesh.Check.decode,Mesh.Check.S]))

theorem first_long {n : ℕ} (h : 6 ≤ n) : val 1 n ≤ 4/5 := by
  exact (propagate (by decide : 1 ≤ 6) h (fun _ => IID.one_decreasing)).trans
    (Mesh.Check.case6.2.trans (by norm_num [Mesh.Check.decode,Mesh.Check.S]))

theorem two_small {n : ℕ} (h : 7 ≤ n) : val 2 n ≤ 179/200 := by
  apply (propagate (by decide : 2 ≤ 7) h (fun _ => IID.two_decreasing)).trans
  obtain ⟨A⟩ := maximizer 1 4
  have a := (Band.estimates A (Band.checked 4 (by decide) (by decide))).2.2
  have e : Band.nominal 4 = 11414364116923838 := by decide +kernel
  rw [e] at a
  norm_num [Band.real,Band.base] at a
  change val (1+1) (1+4+2) ≤ 179/200
  rw [A.sharp,←one_div,div_le_iff₀ A.fee_pos]
  linarith only [a]

theorem three_small {n : ℕ} (h : 4 ≤ n) : 1/8 ≤ (3:ℝ)*(1-val 3 n) := by
  have a := IID.three_first.1
  rw [IID.original le_rfl,IID.original (by decide : 3 ≤ 4),
      show val 3 3=1 from full_val 2] at a
  linarith only [a,propagate (by decide : 3 ≤ 4) h (fun _ => IID.three_decreasing)]

theorem crude {k M : ℝ} (hk : 4 ≤ k) (hm : 2*k ≤ M) :
    1/8 ≤ Moment.estimate k M := by
  have ht : 8 ≤ M := by linarith only [hk,hm]
  have kp : 0 < k := by linarith only [hk]
  have mp : 0 < M := by linarith only [ht]
  let D := √(k*M/(k+M))
  have dp : 0 < D := by unfold D;positivity
  have eq : D^2*(k+M)=k*M := by
    unfold D
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have low : 1 ≤ D := by
    have a : 1 ≤ D^2 := by
      apply le_of_mul_le_mul_right _ (show 0 < k+M by positivity)
      linarith only [eq,hk,ht,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr ht)]
    by_contra! hl
    linarith only [a,mul_pos (sub_pos.mpr hl) (add_pos dp zero_lt_one)]
  have b : D^2 ≤ k := by
    apply le_of_mul_le_mul_right _ (show 0 < k+M by positivity)
    linarith only [eq,sq_nonneg k]
  have d : D/M ≤ 1/4 := by
    rw [div_le_iff₀ mp]
    have z : D ≤ k/2 := by linarith only [hk,b,sq_nonneg (D-2)]
    linarith only [hm,z]
  have e : D/k ≤ 1/2 := by
    rw [div_le_iff₀ kp]
    linarith only [hk,b,sq_nonneg (D-2)]
  have d₀ : 0 ≤ D/M := by positivity
  have e₀ : 0 ≤ D/k := by positivity
  have t : 1/8 ≤ Moment.target (D/M) (D/k) := by
    unfold Moment.target
    linarith only [e₀,mul_le_mul_of_nonneg_left e e₀,
      mul_le_mul_of_nonneg_right d e₀,mul_le_mul d d d₀ (by norm_num)]
  change 1/8 ≤ D*Moment.target (D/M) (D/k)
  exact t.trans (le_mul_of_one_le_left (by linarith only [t]) low)

theorem small_loss {n k : ℕ} (hk : 3 ≤ k) (hn : 3*k < n) :
    1/8 ≤ k*(1-val k n) := by
  rcases eq_or_lt_of_le hk with e|e
  · subst k
    push_cast
    exact three_small (by omega)
  have u := IID.moment_loss (k:=k) (N:=n) (by omega) (by omega)
  rw [IID.original (by omega)] at u
  have c : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have f : (3:ℝ)*k ≤ n := by exact_mod_cast hn.le
  exact (crude c (by linarith only [f])).trans u.le

end
end Prophet58.Score
