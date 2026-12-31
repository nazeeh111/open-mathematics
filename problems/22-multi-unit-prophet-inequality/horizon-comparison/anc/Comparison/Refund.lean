import Comparison.Schedule
import Comparison.TailCount

/-! Pay only the part of the power moment assigned to interior
decisions. The witness gives a trial cutoff and a lower bound on
the shifted binomial tail. The checker verifies both at the actual
budgets before changing the amount charged. -/
namespace Prophet58.Support
open Channel Set
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500

structure Discount where
  row : Invoice
  gross : ℕ
  cut : Channel.Cut

namespace Discount
def valid (x : Discount) (a : Angle) (H K M saving : ℕ) : Bool :=
  let q := x.row
  a.sizeTest K q.step && a.priceTest K q.mu &&
  allow K a.B q.dlo q.dhi q.loss && bill K a.B a.low.deg q.mu x.gross &&
  x.cut.ok (K-1) (M-2) a.low.deg q.rate q.dlo q.loss &&
  decide (x.gross*(S-x.cut.credit) ≤ q.fee*S ∧
    S^2*K ≤ q.rate*S*K + q.loss*q.dlo ∧ saving ≤ q.loss ∧
    (H*S + q.rate*q.fee)*a.band.R*S ≤ q.step*q.dlo*(q.loss-saving))

variable {k m j H u saving : ℕ} {a : Angle} {x : Discount}
  {h μ d : ℝ} {W : ℕ → ℝ → ℝ} {ss : List Patch}

noncomputable section

theorem reduce {amount : ℝ} (s : 0 ≤ amount)
    (hc : x.cut.credit ≤ S) (e : x.gross*(S-x.cut.credit) ≤ x.row.fee*S) :
    (x.row.rate/(S:ℝ)) * ((amount * (x.gross/(S:ℝ))) * (1-x.cut.credit/(S:ℝ))) ≤
      x.row.rate/(S:ℝ) * (amount * (x.row.fee/(S:ℝ))) := by
  have i := (Nat.cast_le (α:=ℝ)).mpr e
  simp only [Nat.cast_mul,Nat.cast_sub hc] at i
  have q : x.gross/(S:ℝ)*(1-x.cut.credit/(S:ℝ)) ≤ x.row.fee/(S:ℝ) := by
    have sp := S_pos
    rw [show 1-x.cut.credit/(S:ℝ) = ((S:ℝ)-x.cut.credit)/S by rw [sub_div,div_self sp.ne'],div_mul_div_comm,
      div_le_div_iff₀ (mul_pos sp sp) sp]
    linarith only [mul_le_mul_of_nonneg_right i sp.le]
  rw [mul_assoc amount]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q s) (by positivity)

theorem cost (C : Calibration k m) (b : Bound k m j h μ W) :
    h * Prophet58.cost (m+2) C.t ≤ W (m+2) 0 +
      factor (k+1) (m+2) μ j * sumFee (pay j) C.t := by
  have hp := b.scale
  have he := cost_le (b.tree C.p C.support.2) C.valid
    (by push_cast; exact le_rfl)
  have a : pos h (m+2) (m+2) = 0 := by simp [pos]
  rw [a,total_price,← add_div,le_div_iff₀ hp,mul_comm _ h] at he
  exact he

theorem net (C : Calibration k m) {amount : ℝ} (s : 0 ≤ amount)
    (v : x.cut.ok k m j x.row.rate x.row.dlo x.row.loss = true)
    (e : x.gross*(S-x.cut.credit) ≤ x.row.fee*S)
    (r : val (k+1) (k+m+3) ≤ x.row.rate/(S:ℝ))
    (d : x.row.dlo/(S:ℝ)*(x.row.loss/(S:ℝ)) < deficit C.t)
    (b : factor (k+1) (m+2) μ j * moment k m j ≤ amount*(x.gross/(S:ℝ)))
    (g : 0 ≤ μ) :
    factor (k+1) (m+2) μ j * sumFee (pay j) C.t ≤
      x.row.rate/(S:ℝ) * (amount * (x.row.fee/(S:ℝ))) := by
  have hc := (Cut.tests v).2.1
  have f : 0 ≤ factor (k+1) (m+2) μ j := by unfold factor; positivity
  have u := mul_le_mul_of_nonneg_left (Cut.sound C v r d).2 f
  have p : 0 ≤ 1-x.cut.credit/(S:ℝ) :=
    sub_nonneg.mpr ((div_le_one S_pos).mpr (Nat.cast_le.mpr hc))
  refine u.trans (le_trans ?_ (reduce s hc e))
  rw [← mul_assoc, mul_left_comm (factor _ _ _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b p) (by positivity)

theorem margin (c : Funnel.checked a H u ss = true)
    (v : x.valid a H (k+1) (m+2) saving = true)
    (e : 1/d ≤ (saving:ℝ)/S)
    (kl : a.band.low ≤ k+1) (ku : k+1 ≤ a.band.high)
    (ml : a.B ≤ m+2) (mu : m+2 ≤ a.L+1) (C : Calibration k m) :
    Prophet58.scale k m / d < deficit C.t - Prophet58.cost (m+2) C.t := by
  let q := x.row
  have cc := c
  simp only [Funnel.checked,Bool.and_eq_true] at cc
  obtain ⟨t,f⟩ := Angle.choose (K:=((k+1:ℕ):ℝ)) cc.1.1
    (Nat.cast_le.mpr kl) (Nat.cast_le.mpr ku)
  obtain ⟨W,ok,w⟩ := Funnel.bound c f ml mu
  have hj := f.data.degree
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel] at v
  obtain ⟨⟨⟨⟨⟨st,pr⟩,al⟩,bi⟩,cut⟩,cr,ra,sl,bu⟩ := v
  have sz := Angle.lower kl ku f st
  have fo := st
  simp only [Angle.sizeTest,decide_eq_true_eq] at fo
  have am := Angle.upper kl ku f fo.1 pr
  have kp : (5:ℝ) ≤ k+1 := by exact_mod_cast (f.data.cap.trans kl)
  have km : (k:ℝ)+1 ≤ (k+1:ℕ) := by simp
  have mm : (a.B:ℝ) ≤ m+2 := by exact_mod_cast ml
  have y := (allow_estimate al kp km mm).trans (Quote.rate_bound (by omega) ra)
  obtain ⟨l,dlo⟩ := allow_bounds al kp km mm
  have dp : (q.dlo:ℝ)/S ≤ Affine.size (k+1) (m+2) := by
    rw [Nat.cast_succ,← div_div] at dlo
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < (k:ℝ)+1)).mp dlo
  have r := (Band.scale_pos f.data.grid).le
  have b := bill_scaled (by omega) (le_refl (k+1)) hj ml bi r
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right am (by positivity : (0:ℝ) ≤ m+2))
    (by positivity : (0:ℝ) ≤ (((m:ℝ)+2)/(k+1))^(a.low.deg+1)))
    (moment_positive k m a.low.deg).le
  have hk := f.data.cap.trans kl
  have hm := f.data.size.trans ml
  have loss := Moment.verified_bound (by omega : 4 ≤ k+1) (by omega : 4 ≤ m+2) C
  have d₀ : q.dlo/(S:ℝ)*(q.loss/(S:ℝ)) < deficit C.t :=
    lt_of_le_of_lt (mul_le_mul dp l (by positivity) (Affine.size_pos (by positivity)
      (by positivity)).le) loss
  have cash := net (x:=x) C r cut cr ((val_cap C (by omega) (by omega)).trans y)
    d₀ (z.trans b) ok.free
  have a₀ := (cost C ok).trans (add_le_add w cash)
  rw [mul_left_comm _ a.band.scaleX,← mul_add] at a₀
  have fin := a₀.trans (Invoice.pricing sl bu sz dp l e)
  have t0 := le_of_mul_le_mul_left fin ok.scale
  rw [show Prophet58.scale k m = Affine.size (k+1) (m+2) by
    unfold Prophet58.scale Affine.size
    rw [show (k:ℝ)+m+3=(k+1:ℝ)+(m+2:ℝ) by ring]]
  change Prophet58.cost _ _ ≤ Moment.estimate (k+1) (m+2) -
      Affine.size (k+1) (m+2) / d at t0
  linarith only [t0,loss]

#print axioms margin
end
end Discount
end Prophet58.Support
