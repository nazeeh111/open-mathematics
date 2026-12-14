import Prophet58.PairProfile

/-!
Scalar inequalities for the squared hinge charge.
All rates are in units of the longer horizon.
-/
namespace Prophet58.Pair
noncomputable section

def penalty (u : ℝ) := (max 0 (u-23/10))^2 / 10
def fee (N x : ℝ) := penalty (N*x)/N
def conj (q : ℝ) := (23*q+25*q^2)/10

theorem fee_nn {N : ℝ} (hn : 0 < N) (x : ℝ) : 0 ≤ fee N x :=
  div_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) hn.le

theorem legendre {u q : ℝ} (hq : 0 ≤ q) : u*q-penalty u ≤ conj q := by
  have b := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (u-23/10)) hq
  unfold penalty conj
  linarith only [b,sq_nonneg (max 0 (u-23/10)-5*q)]

theorem scale_pos : 0 < (W:ℝ) := by norm_num [W,S]

def toReal (x : ℕ) := (x:ℝ)/W

theorem add_real (x y : ℕ) : toReal (x+y) = toReal x + toReal y := by
  simp [toReal,add_div]

theorem sub_real (x y : ℕ) (h : x ≤ y) :
    toReal (y-x) = toReal y - toReal x := by
  rw [toReal,toReal,toReal,Nat.cast_sub h,sub_div]

theorem mono_real : Monotone toReal :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) scale_pos.le

theorem sub_relax (x y : ℕ) : (x:ℝ)-(y:ℝ) ≤ ↑(x-y) := by
  rcases le_total y x with h|h
  · rw [Nat.cast_sub h]
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)

theorem one_step {g : ℝ} {n z c : ℕ} (hg : 0 ≤ g)
    (h : g ≤ 1-(1+quant z)*tick n) :
    g^2 - toReal c ≤ toReal (residual n z c) := by
  let u := 1024*S-(S+z)*n
  have p : (0:ℝ) < S := by norm_num [S]
  have a : g*(1024*S) ≤ u := by
    apply le_trans _ (sub_relax _ _)
    push_cast
    unfold quant tick at h
    have b := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 1024*S by positivity)
    refine b.trans_eq ?_
    field_simp
    ring
  have b : g^2*W ≤ (u:ℝ)^2 := by
    have h2 := pow_le_pow_left₀ (by positivity) a 2
    rw [mul_pow] at h2
    simpa only [W,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using h2
  have e := sub_relax (u^2) c
  rw [Nat.cast_pow] at e
  change g^2-(c:ℝ)/W ≤ (↑(u^2-c):ℝ)/W
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ scale_pos]
  linarith only [b,e]

theorem price_test {r d : ℕ} (h : r * (23*W+25*r) ≤ 10*1024*W*d) :
    conj (toReal r) ≤ 1024*toReal d := by
  have e := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at e
  have hw := scale_pos
  unfold conj toReal
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 10*(W:ℝ)^2 by positivity)
  calc
    _ = (r:ℝ)*(23*W+25*r) := by field_simp;ring
    _ ≤ 10240*W*d := e
    _ = _ := by field_simp;ring

theorem allowed_step {i j z c d : ℕ} {g u : ℝ} (hg : 0 ≤ g) (hu : 0 ≤ u)
    (h : allowed i j g) (hc : slope (i-j) z c d = true) :
    u*(g^2-toReal c)-penalty u ≤ 1024*toReal d := by
  simp only [slope,decide_eq_true_eq] at hc
  have a := one_step hg (h _ hc.1 hc.2.1) (c := c)
  have b : 0 ≤ toReal (residual (i-j) z c) :=
    div_nonneg (Nat.cast_nonneg _) scale_pos.le
  exact (sub_le_sub (mul_le_mul_of_nonneg_left a hu) le_rfl).trans
    ((legendre b).trans (price_test hc.2.2))

end
end Prophet58.Pair
