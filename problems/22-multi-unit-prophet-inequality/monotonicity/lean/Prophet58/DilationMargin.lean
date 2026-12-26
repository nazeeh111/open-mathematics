import Prophet58.DilationFee
import Prophet58.DilationLoss
import Prophet58.ChannelStep
import Prophet58.DilationSource

/-! The new comparison on a complete subinterval of a certified table. -/
namespace Prophet58.Dilation
noncomputable section
open Channel
set_option maxHeartbeats 1800000

variable {z : Slower} {k n : ℕ} {b : Table}

theorem table_gap (grid : Moment.Jet.cover 8 0 0 2 = true)
    (ok : Spline b) (rz : z.ok b.meta = true)
    (lo : z.l ≤ k+1) (hi : k+1 ≤ z.u)
    (hm : z.B ≤ n+2) (C : Calibration k n) :
    Prophet58.scale k n/10000 < deficit C.t - cost (n+2) C.t := by
  have h := ok.good
  have r := checks rz
  have t := r.prices h
  have q : (z.B:ℝ) ≤ n+2 := by exact_mod_cast hm
  have a := r.slow h lo hi q
  have d := t.loss_bound lo hi q
  have kl : 4 ≤ k+1 := by have := t.lo;omega
  have ml : 4 ≤ n+2 := by have := r.b;omega
  have p := mesh_pos (Nat.succ_pos k)
  have c := Moment.estimate_bound grid kl ml C
  rw [Nat.cast_succ] at d
  have l := d.trans_lt (mul_lt_mul_of_pos_left c p)
  have u := t.rate_bound lo hi hm C l
  obtain ⟨F,w⟩ := ok.walk (r.lo.trans lo) (hi.trans r.hi)
  have g := raw_cost w h a C
  have y := div_le_div_of_nonneg_left (micro_nn b.meta.slope) t.bp
    (q.trans (a.length (by positivity)))
  have e := g.trans (add_le_add (add_le_add le_rfl y) (r.fee h lo hm C u))
  have eq : Prophet58.scale k n =
      Real.sqrt (((↑(k+1:ℕ):ℝ))*((n:ℝ)+2)/(↑(k+1:ℕ)+(n+2:ℝ))) := by
    rw [Nat.cast_succ,show (k:ℝ)+1+(n+2)=k+n+3 by ring]
    rfl
  have f := (t.bounds lo hi q eq).2.1
  apply lt_of_mul_lt_mul_left _ p.le
  apply lt_of_mul_lt_mul_left _ a.space.1.le
  linarith only [mul_lt_mul_of_pos_left l a.space.1,r.final h,e,
    mul_le_mul_of_nonneg_left f a.space.1.le]

theorem transfer (C : Calibration k n)
    (v : Prophet58.scale k n/10000 < deficit C.t - cost (n+2) C.t) :
    (1/10)*requested (k+1) (k+n+2) < val (k+1) (k+n+2) - val (k+1) (k+n+3) := by
  rw [normalize,← mul_div_assoc,show (1/10)*(Prophet58.scale k n/1000)=
    Prophet58.scale k n/10000 by ring]
  have u : 0 ≤ Prophet58.scale k n/10000 := by unfold Prophet58.scale;positivity
  have e : (n:ℝ)+2 ≤ (n+2:ℝ)*(k+n+2:ℝ) := by
    exact le_mul_of_one_le_right (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) n])
  have t := (div_le_div_of_nonneg_left u (by positivity) e).trans_lt
    (div_lt_div_of_pos_right v (by positivity))
  have r := lt_min (div_lt_div_of_pos_right v (by positivity : 0 < (n+2:ℝ)*(k+n+2:ℝ))) t
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_right r _).trans_le
    (by rw [add_comm]; exact C.comparison))

end
end Prophet58.Dilation
