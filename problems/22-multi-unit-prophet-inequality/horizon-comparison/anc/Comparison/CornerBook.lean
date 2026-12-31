import Comparison.Refund
import Comparison.CornerBill

/-! A group of budgets can share both the transition inequalities
and a single pair of binomial sums. Within a group only the scalar
comparisons vary with the selection budget. -/
namespace Prophet58.Support
open Channel Set
set_option maxHeartbeats 4200000
set_option maxRecDepth 7800

structure Corner where
  last : ℕ
  stop : ℕ
  rate : ℕ
  lo : ℕ
  loss : ℕ
  tail : Channel.Cut

structure Receipt where
  row : Invoice
  gross : ℕ
  top : Corner

namespace Receipt

def valid (x : Receipt) (a : Angle) (H K saving : ℕ) : Bool :=
  let q := x.row
  let y := x.top
  a.sizeTest K q.step && a.priceTest K q.mu &&
  allow K a.B q.dlo q.dhi q.loss && bill K a.B a.low.deg q.mu x.gross &&
  y.tail.ok (y.last-1) (y.stop-2) a.low.deg y.rate y.lo y.loss &&
  decide (K ≤ y.last ∧ a.L+1 ≤ y.stop ∧ 0 < y.tail.b ∧ q.rate ≤ y.rate ∧
    y.lo*y.loss ≤ q.dlo*q.loss ∧ x.gross*(S-y.tail.credit) ≤ q.fee*S ∧
    S^2*K ≤ q.rate*S*K + q.loss*q.dlo ∧ saving ≤ q.loss ∧
    (H*S + q.rate*q.fee)*a.band.R*S ≤ q.step*q.dlo*(q.loss-saving))

def check (a : Angle) (H saving : ℕ) : ℕ → List Receipt → Bool
  | K, [] => decide (a.band.high < K)
  | K, q::qs => q.valid a H K saving && check a H saving (K+1) qs

variable {k m j H u saving : ℕ} {a : Angle} {x : Receipt}
  {h μ d : ℝ} {W : ℕ → ℝ → ℝ} {ss : List Patch}

noncomputable section
theorem net (C : Calibration k m) {amount : ℝ} (s : 0 ≤ amount)
    (v : x.top.tail.ok (x.top.last-1) (x.top.stop-2) j x.top.rate x.top.lo x.top.loss = true)
    (kl : k+1 ≤ x.top.last) (ml : m+2 ≤ x.top.stop) (jl : j ≤ m+1)
    (p : 0 < x.top.tail.b) (ur : x.row.rate ≤ x.top.rate)
    (payable : x.top.lo*x.top.loss ≤ x.row.dlo*x.row.loss)
    (e : x.gross*(S-x.top.tail.credit) ≤ x.row.fee*S)
    (r : val (k+1) (k+m+3) ≤ x.row.rate/(S:ℝ))
    (d : x.row.dlo/(S:ℝ)*(x.row.loss/(S:ℝ)) < deficit C.t)
    (b : factor (k+1) (m+2) μ j * moment k m j ≤ amount*(x.gross/(S:ℝ)))
    (g : 0 ≤ μ) :
    factor (k+1) (m+2) μ j * sumFee (pay j) C.t ≤
      x.row.rate/(S:ℝ) * (amount * (x.row.fee/(S:ℝ))) := by
  have hc := (Cut.tests v).2.1
  have f : 0 ≤ factor (k+1) (m+2) μ j := by unfold factor; positivity
  have cap := r.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ur) S_pos.le)
  have lo : x.top.lo/(S:ℝ)*(x.top.loss/(S:ℝ)) < deficit C.t := by
    apply lt_of_le_of_lt _ d
    rw [div_mul_div_comm, div_mul_div_comm]
    exact div_le_div_of_nonneg_right (by exact_mod_cast payable) (by positivity)
  have share := Cut.share C v p (by omega) (by omega) jl cap lo
  have pr : 0 ≤ 1-x.top.tail.credit/(S:ℝ) :=
    sub_nonneg.mpr ((div_le_one S_pos).mpr (Nat.cast_le.mpr hc))
  have vv : 0 ≤ val (k+1) (k+m+3) :=
    val_lower (fun L => div_nonneg (online_nonnegative _ _ _)
      (L.positive.le.trans (prophet_min L _ _)))
  have ma := (moment_positive k m j).le
  have disc := (pay_truncated C jl).trans
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left share 1) (mul_nonneg vv ma)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r ma) pr))
  refine (mul_le_mul_of_nonneg_left disc f).trans
    (le_trans ?_ (Discount.reduce (x:=⟨x.row,x.gross,x.top.tail⟩) s hc e))
  rw [← mul_assoc, mul_left_comm (factor _ _ _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b pr) (by positivity)

theorem margin (c : Funnel.checked a H u ss = true)
    (v : x.valid a H (k+1) saving = true)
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
  obtain ⟨⟨⟨⟨⟨st,pr⟩,al⟩,bi⟩,cut⟩,kc,mc,p,ur,pa,cr,ra,sl,bu⟩ := v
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
  have cash := net (x:=x) C r cut kc (mu.trans mc) (by omega) p ur pa cr ((val_cap C (by omega) (by omega)).trans y)
    d₀ (z.trans b) ok.free
  have a₀ := (Discount.cost C ok).trans (add_le_add w cash)
  rw [mul_left_comm _ a.band.scaleX,← mul_add] at a₀
  have fin := a₀.trans (Invoice.pricing sl bu sz dp l e)
  have t0 := le_of_mul_le_mul_left fin ok.scale
  rw [show Prophet58.scale k m = Affine.size (k+1) (m+2) by
    unfold Prophet58.scale Affine.size
    rw [show (k:ℝ)+m+3=(k+1:ℝ)+(m+2:ℝ) by ring]]
  change Prophet58.cost _ _ ≤ Moment.estimate (k+1) (m+2) -
      Affine.size (k+1) (m+2) / d at t0
  linarith only [t0,loss]

variable {qs : List Receipt} {l K : ℕ}

theorem lookup (v : check a H saving l qs = true) (kl : l ≤ K)
    (ku : K ≤ a.band.high) : ∃ q : Receipt, q.valid a H K saving = true := by
  induction qs generalizing l with
  | nil =>
    simp only [check,decide_eq_true_eq] at v
    omega
  | cons q qs ih =>
    simp only [check,Bool.and_eq_true] at v
    rcases kl.eq_or_lt with h|h
    · exact ⟨q,h ▸ v.1⟩
    exact ih v.2 h

theorem gap (c : Funnel.checked a H u ss = true)
    (v : check a H saving a.band.low qs = true) (e : 1/d ≤ (saving:ℝ)/S)
    (hd : 0 ≤ d) (kl : a.band.low ≤ K) (ku : K ≤ a.band.high)
    (ml : a.B ≤ m+1) (mu : m+1 ≤ a.L+1) :
    1/(d*((K:ℝ)+m)) * Real.sqrt ((K:ℝ)/(((K:ℝ)+m+1)*(m+1))) <
      IID.ratioInf K (K+m) - IID.ratioInf K (K+m+1) := by
  have cc := c
  simp only [Funnel.checked,Bool.and_eq_true] at cc
  have hk := (Angle.good cc.1.1).cap.trans kl
  have hm := (Angle.good cc.1.1).size.trans ml
  cases K with
  | zero => omega
  | succ K =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨C⟩ := calibration K m
      obtain ⟨q,r⟩ := lookup v kl ku
      have g := from_margin C hd (margin c r e kl ku ml mu C)
      unfold requested at g
      push_cast at g
      rw [show (K:ℝ)+m+2+1-(K+1) = m+2 by ring,show (K:ℝ)+m+2+1=K+m+3 by ring] at g
      rw [show K+1+(m+1) = K+m+2 by omega]
      push_cast
      convert g using 1
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

#print axioms gap
end
end Receipt
end Prophet58.Support
