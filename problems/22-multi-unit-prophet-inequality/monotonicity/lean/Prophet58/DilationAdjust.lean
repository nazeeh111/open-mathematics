import Prophet58.DilationRates
import Prophet58.DilationShift

/-! The scale tests imply the displacement condition at all
reachable real states, including those left of the spline support. -/
namespace Prophet58.Dilation
noncomputable section
open Channel Set
set_option maxHeartbeats 1500000

variable {m : Meta} {z : Slower} {k : ℕ} {M : ℝ}

theorem Checks.exp (r : Checks z m) :
    1 ≤ (27/10:ℝ)^z.log*micro z.eps := by
  have a := (Nat.cast_le (α:=ℝ)).mpr r.logarithm
  push_cast at a
  rw [micro,div_pow,div_mul_div_comm,le_div_iff₀ (mul_pos (by positivity) S_pos)]
  linarith only [a]

theorem Checks.room (r : Checks z m) (h : Good m) (lo : z.l ≤ k) (hi : k ≤ z.u) :
    Channel.center m ≤ mesh k * ((m.zone.R:ℝ)*micro z.rho) * z.shift := by
  have hk : 0 < k := (by decide : 0 < 5).trans_le ((h.lo.trans r.lo).trans lo)
  have y : (k:ℝ) ≤ (z.radius:ℝ)^2 := by exact_mod_cast hi.trans r.cap
  have u : 1 ≤ mesh k * (z.radius:ℝ) := by
    rw [mesh,one_div,le_inv_mul_iff₀ (by positivity : 0 < Real.sqrt (k:ℝ)),mul_one]
    exact (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,y⟩
  have a := (Nat.cast_le (α:=ℝ)).mpr r.left
  push_cast at a
  have v : Channel.center m * z.radius ≤ (m.zone.R:ℝ)*micro z.rho*z.shift := by
    norm_num [Channel.center,micro,S] at a ⊢
    linarith only [a]
  have q : 0 ≤ Channel.center m := by unfold Channel.center;positivity
  linarith only [mul_le_mul_of_nonneg_left u q,
    mul_le_mul_of_nonneg_left v (mesh_pos hk).le]

theorem Checks.slow (r : Checks z m) (h : Good m)
    (lo : z.l ≤ k) (hi : k ≤ z.u) (hm : (z.B:ℝ) ≤ M) :
    Shift m k M (micro z.eps) (micro z.rho) := by
  have short := (div_lt_one S_pos).mpr (Nat.cast_lt.mpr r.short)
  have p : 0 < micro z.eps := div_pos (Nat.cast_pos.mpr r.positive) S_pos
  have b : 0 < micro z.rho := div_pos (Nat.cast_pos.mpr r.wide) S_pos
  have y := (Nat.cast_le (α:=ℝ)).mpr r.scale
  have f := (Nat.cast_le (α:=ℝ)).mpr r.time
  push_cast at y f
  have ad : micro z.rho+(1+(z.log:ℝ))*micro z.eps ≤ 1 := by
    norm_num [micro,S] at y ⊢
    linarith only [y]
  have nn : 0 ≤ (1+(z.log:ℝ))*micro z.eps := by positivity
  have lim : micro z.rho ≤ 1 := (le_add_of_nonneg_right nn).trans ad
  refine ⟨⟨p.le,short⟩,⟨b,lim⟩,valid_scale p r.exp ad,z.shift,Nat.cast_nonneg _,
    r.room h lo hi,?_⟩
  have yb := (r.prices h).bp
  apply (div_le_div_of_nonneg_left (by positivity) yb hm).trans
  rw [div_le_iff₀ yb]
  norm_num [micro,S,allowance,size] at f ⊢
  linarith only [f]

end
end Prophet58.Dilation
