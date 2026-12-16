import Prophet58.AffineMass
import Prophet58.AffineVerified

/-! The common calibrated cutoff lies below the certified price.
This bounds the cost on the original tree and needs no test of
the policy or its distribution over histories. -/
namespace Prophet58.Affine.Grid
noncomputable section
open Calibration
variable {j k m q c : ℕ} (C : Calibration k m)

theorem cutoff (hj : j=0 ∨ k+1 ≤ j)
    (pc : price j (m+2) q c = true) (loss : c/(S:ℝ) < deficit C.t) :
    C.p ≤ q/(P:ℝ) := by
  by_cases hj0 : j=0
  · simp only [price,if_pos hj0,decide_eq_true_eq] at pc
    rw [pc,div_self Ppos.ne']
    exact C.support.2.le
  simp only [price,if_neg hj0,Bool.and_eq_true,decide_eq_true_eq] at pc
  have f := integral_price (j-1) (m+2) q c pc.1 pc.2
  rw [C.exact_deficit] at loss
  have hv : val (k+1) (k+m+3) ≤ 1 := by
    by_contra! h
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr h.le)) ((div_nonneg (Nat.cast_nonneg c) Spos.le).trans_lt loss)
  rw [C.tail_identity] at loss
  by_contra! h
  have nn : 0 ≤ q/(P:ℝ) := div_nonneg (Nat.cast_nonneg _) Ppos.le
  have u := tail_mono (m := m+2) (show k ≤ j-1 by omega)
    (p := C.p) ⟨C.support.1.le,C.support.2.le⟩
  have w := u.trans (tail_anti nn h.le C.support.2.le)
  have b : 0 ≤ betaTail k (m+2) C.p :=
    tail_nonneg ⟨C.support.1.le,C.support.2.le⟩
  have e := mul_le_mul_of_nonneg_right hv b
  rw [one_mul] at e
  push_cast at f
  rw [mul_assoc] at loss
  exact not_lt.mpr f (loss.trans_le
    (mul_le_mul_of_nonneg_left (e.trans w) (by positivity)))

theorem cost_bound (hj : j=0 ∨ k+1 ≤ j)
    (pc : price j (m+2) q c = true) (loss : c/(S:ℝ) < deficit C.t)
    (grid : ∃ d : Data, d.n=m+1 ∧ d.q=q ∧ d.certificate=true ∧ d.root ≤ c) :
    cost (m+2) C.t ≤ c/(S:ℝ) := by
  obtain ⟨d,n,rfl,ok,hi⟩ := grid
  have t := d.total (show m+2 ≤ d.n+1 by omega)
    (cutoff C hj pc loss) C.support.2 ok C.valid
  exact t.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) Spos.le)

end
end Prophet58.Affine.Grid
