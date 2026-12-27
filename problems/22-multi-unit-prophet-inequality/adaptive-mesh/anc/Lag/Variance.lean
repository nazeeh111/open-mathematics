import Lag.Curve
import Lag.Reserve

/-! Bounding the variance at every mesh point and in every cell. -/
namespace Prophet58.Lag.Mesh
noncomputable section
open Coin Bulk
set_option maxHeartbeats 800000

variable {m : ℕ} (G : Mesh m) {i j : ℕ} {u : ℝ}

theorem zero_var : G.var 0 = 0 := by
  simp [var,initial,centered,on_one]

theorem payment (a : G.x i ≤ u) (b : u ≤ G.x (i+1))
    (hz : G.z i ≤ G.x (j+1)) :
    G.fraction i u*G.rate i j ≤ G.reserve u -
      ((1-G.fraction i u)*G.reserve (G.x i)+G.fraction i u*G.reserve (G.z i)) := by
  have k := G.len a b
  have d := G.transition_bound a b hz
  have e := G.transition_bound ((G.back i).2.trans a) b hz
  have t := G.mean i u
  have x : (1-G.fraction i u)*(u-G.x i)+G.fraction i u*(u-G.z i) =
      G.fraction i u := by linarith only [t]
  have y := congrArg (fun z : ℝ => z*G.rate i j) x
  dsimp only at y
  linarith only [y,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (k.2.trans G.hu.le)),
    mul_le_mul_of_nonneg_left e k.1]

def paid (i : ℕ) : Prop := ∀ u, G.x i ≤ u → u ≤ G.x (i+1) →
  G.var u ≤ G.reserve u+G.fraction i u*(G.q-G.fraction i u)*G.g i^2

theorem piece (h : G.var (G.x i) ≤ G.reserve (G.x i))
    (e : G.z i ≤ G.x (j+1))
    (t : G.var (G.z i) ≤ G.reserve (G.z i)+G.q^2/4*G.g j^2) : G.paid i := by
  intro u a b
  have k := G.len a b
  have d := G.payment a b e
  unfold rate at d
  rw [G.variance_step a b]
  linarith only [d,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (k.2.trans G.hu.le)),
    mul_le_mul_of_nonneg_left t k.1]

theorem last (h : G.paid i) : G.var (G.x (i+1)) ≤ G.reserve (G.x (i+1)) := by
  have e : G.fraction i (G.x (i+1)) = G.q :=
    mul_right_cancel₀ (G.pos i).ne' (by rw [G.position,G.move];ring)
  simpa only [e,sub_self,mul_zero,zero_mul,add_zero] using
    h _ (G.strict.monotone (Nat.le_succ i)) le_rfl

theorem inside (h : G.paid i) (a : G.x i ≤ u) (b : u ≤ G.x (i+1)) :
    G.var u ≤ G.reserve u + G.q^2/4*G.g i^2 := by
  have e : G.fraction i u*(G.q-G.fraction i u) ≤ G.q^2/4 := by
    linarith only [sq_nonneg (2*G.fraction i u-G.q)]
  exact (h _ a b).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right e (sq_nonneg _)))

theorem charged (i : ℕ) : G.paid i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have a : G.var (G.x i) ≤ G.reserve (G.x i) := by
      cases i with
      | zero => rw [G.start,G.zero_var,G.zero_reserve]
      | succ i => exact G.last (ih i (Nat.lt_succ_self _))
    rcases (G.back i).2.eq_or_lt with e|e
    · refine G.piece (j:=i) a ((G.back i).2.trans (G.strict.monotone (Nat.le_succ i))) ?_
      rw [e]
      exact a.trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨j,r,s⟩ := G.cell (G.back i).1 (e.trans (G.range i).2)
    have ji : j < i := G.strict.lt_iff_lt.mp (r.trans_lt e)
    exact G.piece a s.le (G.inside (ih j ji) r s.le)

theorem cost_variance (a : 0 ≤ u) (b : u < (m:ℝ)+2) :
    G.var u ≤ factor G.q*(((m:ℝ)+2)*area m 1)+G.q := by
  obtain ⟨i,r,s⟩ := G.cell a b
  have d := G.inside (G.charged i) r s.le
  have t := mul_le_of_le_one_right (by positivity : 0 ≤ G.q^2/4)
      (show G.g i ^ 2 ≤ 1 from pow_le_one₀ (G.pos i).le (G.g_le i))
  exact d.trans ((add_le_add le_rfl t).trans (G.ceiling b.le))

end
end Prophet58.Lag.Mesh
