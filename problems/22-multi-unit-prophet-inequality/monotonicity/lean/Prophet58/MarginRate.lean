import Prophet58.MarginCharge
import Prophet58.MarginGuard
import Prophet58.AffineSingle

/-! An upper test expressed solely in terms of the price, the samples
and a bound on the binomial tail. It works throughout a rectangle. -/
namespace Prophet58.Margin
noncomputable section
open Set Threshold Calibration Affine
set_option maxHeartbeats 1200000

variable {k i m n L : ℕ} {q R a c : ℝ} {H g B : ℝ → ℝ}

theorem tail_lower_rejections (k : ℕ) (h : n ≤ m) (hq : q ∈ unit) :
    betaTail k m q ≤ betaTail k n q := by
  induction m,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    apply le_trans _ ih
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℝ) < m+1)
    rw [Affine.next_rejection]
    exact mul_nonneg (norm_pos _ _).le (weight_pos _ _ hq)

theorem positive_rate (k m : ℕ) : 0 < val (k+1) (k+m+3) := by
  rw [show k+m+3=k+(m+1)+2 by omega]
  exact ratio_positive k (m+1)

theorem cutoff_bound (C : Calibration k m) (hk : k ≤ i) (hl : n ≤ m)
    (hq : q ∈ unit) (hr : (m+2:ℝ)*val (k+1) (k+m+3) ≤ R)
    (h : R * betaTail i (n+2) q < deficit C.t) : C.p < q := by
  by_contra! l
  have t := tail_anti hq.1 l C.support.2.le (k:=k) (m:=m+2)
  have u := (t.trans (tail_mono hk hq)).trans
    (tail_lower_rejections i (Nat.add_le_add_right hl 2) hq)
  have p := positive_rate k m
  have v : 0 ≤ betaTail k (m+2) C.p := tail_nonneg ⟨C.support.1.le,C.support.2.le⟩
  have f := mul_le_mul hr u v ((mul_nonneg (by positivity) p.le).trans hr)
  rw [C.exact_deficit,C.tail_identity] at h
  exact (not_le.mpr h) f

theorem bill_bound (C : Calibration k m) (hk : k ≤ i) (hl : n ≤ m)
    (hq : q ∈ unit) (hr : (m+2:ℝ)*val (k+1) (k+m+3) ≤ R)
    (h : R * betaTail i (n+2) q < deficit C.t)
    (hc : Continuous H) (hv : ConvexOn ℝ (Icc 0 q) H)
    (hu : MonotoneOn H unit) (hn : ∀ x ∈ unit, 0 ≤ H x)
    (hg : ∀ x, 0 < x → x ≤ q → g x ≤ H x) :
    sumFee g C.t ≤ price i n q R H := by
  have cut := (cutoff_bound C hk hl hq hr h).le
  have hp : C.p ∈ unit := ⟨C.support.1.le,C.support.2.le⟩
  have u := pooled C hc (hv.subset (Icc_subset_Icc le_rfl cut) (convex_Icc _ _))
    hu hn (fun x l b => hg x l (b.trans cut))
  have t := order hk (Nat.add_le_add_right hl 2) (clamped_cont C.support.2 hc)
    (clamped_mono hp.1 C.support.2 hn hu)
  have r : 0 ≤ R := (mul_nonneg (by positivity) (positive_rate k m).le).trans hr
  have f := mul_le_mul hr t (average_nn k (m+2) (fun _ hx => clamped_nn hp hn hx)) r
  have w := reduced i n hp C.support.2 hq cut hc hu hn r
  have d := mul_le_mul_of_nonneg_left h.le
    (div_nonneg (hn C.p hp) (sub_nonneg.mpr hp.2))
  linarith only [u,f,w,d]

theorem priced_program (C : Calibration k m) (hk : k ≤ i) (hl : n ≤ m)
    (hL : m+2 ≤ L) (hr : (m+2:ℝ)*val (k+1) (k+m+3) ≤ R)
    (h : R * betaTail i (n+2) q < deficit C.t)
    (hc : Continuous H) (hv : ConvexOn ℝ (Icc 0 q) H)
    (hu : MonotoneOn H unit) (hn : ∀ x ∈ unit, 0 ≤ H x)
    (hg : ∀ x, 0 < x → x ≤ q → fee B x ≤ H x)
    {D : ℕ → Samples} (prog : Program L D a q B) (root : (D L).atMost L c) :
    cost (m+2) C.t ≤ c + price i n q R H := by
  have hq : q ∈ unit := ⟨prog.pos.le.trans prog.order,prog.last.le⟩
  have t := (cutoff_bound C hk hl hq hr h).le
  have e := tighten (prog.envelope hL) t
  have z := cost_le e C.valid (by push_cast; exact le_rfl)
  have r := prog.increase hL le_rfl
  push_cast at r
  exact z.trans (add_le_add (r.trans (sample root))
    (bill_bound C hk hl hq hr h hc hv hu hn hg))

end
end Prophet58.Margin
