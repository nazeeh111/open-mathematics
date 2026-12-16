import Prophet58.AffineSecant
import Prophet58.AffinePricing

/-! Verify the rational lower bound at the first selection budget
of an interval, then extend it throughout the interval. -/
namespace Prophet58.Affine.Grid
noncomputable section
variable {k m c : ℕ}

private theorem squares {x y r z : ℝ} (hr : 0 < r) (hy : 0 ≤ y)
    (h : x^2*r ≤ y^2*z) {w : ℝ} (hw : 0 ≤ w) (h₂ : w^2*r=z) :
    x ≤ y*w := by
  rw [← h₂,← mul_assoc,← mul_pow] at h
  have a := le_of_mul_le_mul_right h hr
  nlinarith only [a,mul_nonneg hy hw]

private theorem identity_real {K M : ℝ} (hk : 0 < K) (hm : 0 < M) :
    100000*K*M*(K+M)*allowed K M =
      (15015*K*M*(K+M)-(1500*M*M+10000*K*M+10300*K*K))*size K M+11750*K*M*M := by
  let D := size K M
  change 100000*K*M*(K+M)*(D*Moment.target (D/M) (D/K)-D/400) =
    (15015*K*M*(K+M)-(1500*M*M+10000*K*M+10300*K*K))*D+11750*K*M*M
  have eq : D^2*(K+M) = K*M := size_sq hk hm
  unfold Moment.target
  field_simp
  linarith only [congrArg
    (fun u : ℝ => u*K^3*M^2*(11750*K*M*M-D*(1500*M*M+10000*K*M+10300*K*K))) eq]

theorem margin_bound (hk : 0 < k) (hm : 0 < m) (h : margin k m c = true) :
    c/(S:ℝ) ≤ allowed k m := by
  have pk : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have pm : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ps : 0 < (S:ℝ) := by norm_num [S]
  have b : 0 < (block k m:ℝ) := by unfold block;push_cast;positivity
  simp only [margin,Bool.and_eq_true,decide_eq_true_eq] at h
  have u : (↑(block k m*c-shift k m*S:ℕ):ℝ)^2*((k:ℝ)+m) ≤
      (↑((linear k m-deduction k m)*S:ℕ):ℝ)^2*((k:ℝ)*m) := by
    rw [← mul_assoc]
    exact_mod_cast h.2
  have v := squares (by positivity) (Nat.cast_nonneg _) u
    (size_pos pk pm).le (size_sq pk pm)
  have f : (block k m:ℝ)*allowed k m =
      ((linear k m:ℝ)-deduction k m)*size k m+shift k m := by
    unfold block linear deduction shift
    push_cast
    exact identity_real pk pm
  have g : (block k m*c:ℕ) ≤ (block k m*c-shift k m*S:ℕ)+shift k m*S :=
    by omega
  have j := (Nat.cast_le (α := ℝ)).mpr g
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul] at j
  rw [Nat.cast_mul,Nat.cast_sub h.1] at v
  rw [div_le_iff₀ ps]
  apply le_of_mul_le_mul_left _ b
  rw [← mul_assoc (block k m:ℝ) (allowed _ _),f]
  linarith only [v,j]

theorem margin_all {K : ℕ} (hk : 0 < k) (hl : k ≤ K) (hm : 4 ≤ m)
    (h : margin k m c = true) : c/(S:ℝ) ≤ allowed K m :=
  (margin_bound hk (by omega) h).trans (allowed_mono (Nat.cast_pos.mpr hk)
    (Nat.cast_le.mpr hl) (by exact_mod_cast hm))

end
end Prophet58.Affine.Grid
