import Comparison.Count
import Comparison.Quote

/-! Once both endpoints pass the local tests, only scalar bounds remain
for an interior capacity. Each invoice uses the same window of pass
budgets. No test depends on the shorter distribution. -/
namespace Prophet58.Support
open Channel

structure Invoice where
  step : ℕ
  mu : ℕ
  rate : ℕ
  fee : ℕ
  loss : ℕ
  dlo : ℕ
  dhi : ℕ

namespace Invoice

def valid (q : Invoice) (a : Angle) (H K saving : ℕ) : Bool :=
  a.sizeTest K q.step && a.priceTest K q.mu &&
  allow K a.B q.dlo q.dhi q.loss && bill K a.B a.low.deg q.mu q.fee &&
  decide (S^2*K ≤ q.rate*S*K + q.loss*q.dlo ∧ saving ≤ q.loss ∧
    (H*S + q.rate*q.fee)*a.band.R*S ≤ q.step*q.dlo*(q.loss-saving))

noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {q : Invoice} {a : Angle} {H k m saving u : ℕ} {ss : List Patch} {d : ℝ}

theorem arithmetic {R : ℕ} (l : saving ≤ q.loss)
    (c : (H*S + q.rate*q.fee)*R*S ≤ q.step*q.dlo*(q.loss-saving)) :
    (R:ℝ)*U*((H:ℝ)/S + (q.rate:ℝ)/S*(q.fee/S)) ≤
      q.step/(S:ℝ)*U*(q.dlo/(S:ℝ))*(q.loss/(S:ℝ)-saving/(S:ℝ)) := by
  have s := S_pos
  have b := (Nat.cast_le (α:=ℝ)).mpr c
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub l] at b
  apply le_of_mul_le_mul_right _ (pow_pos s 3)
  calc
    _ = (((H:ℝ)*S+q.rate*(q.fee:ℝ))*R*S)*U := by field_simp; ring
    _ ≤ ((q.step:ℝ)*q.dlo*(q.loss-(saving:ℝ)))*U :=
      mul_le_mul_of_nonneg_right b U_pos.le
    _ = _ := by field_simp; ring

theorem pricing {D L h : ℝ}
    (l : saving ≤ q.loss)
    (c : (H*S + q.rate*q.fee)*a.band.R*S ≤ q.step*q.dlo*(q.loss-saving))
    (st : (q.step:ℝ)/S ≤ h) (s : (q.dlo:ℝ)/S ≤ D)
    (p : (q.loss:ℝ)/S ≤ L) (e : 1/d ≤ (saving:ℝ)/S) :
    a.band.scaleX*((H:ℝ)/S + (q.rate:ℝ)/S*(q.fee/S)) ≤
      h*U*(D*L-D/d) := by
  have hp := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans st
  have hh := mul_le_mul_of_nonneg_right st U_pos.le
  have g := mul_le_mul hh s (by positivity) (mul_nonneg hp U_pos.le)
  have h0 : (saving:ℝ)/S ≤ q.loss/(S:ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr l) S_pos.le
  calc
    _ ≤ _ := arithmetic l c
    _ ≤ h*U*D*(L-1/d) :=
      mul_le_mul g (sub_le_sub p e) (sub_nonneg.mpr h0) ((by positivity : (0:ℝ) ≤
        q.step/(S:ℝ)*U*(q.dlo/(S:ℝ))).trans g)
    _ = _ := by ring

theorem paid (c : Funnel.checked a H u ss = true)
    (v : q.valid a H (k+1) saving = true) (e : 1/d ≤ (saving:ℝ)/S)
    (kl : a.band.low ≤ k+1) (ku : k+1 ≤ a.band.high)
    (ml : a.B ≤ m+2) (mu : m+2 ≤ a.L+1) :
    Quote.Paid d k m := by
  have cc := c
  simp only [Funnel.checked,Bool.and_eq_true] at cc
  obtain ⟨t,f⟩ := Angle.choose (K:=((k+1:ℕ):ℝ)) cc.1.1
    (Nat.cast_le.mpr kl) (Nat.cast_le.mpr ku)
  obtain ⟨W,ok,w⟩ := Funnel.bound c f ml mu
  have hj := f.data.degree
  refine ⟨a.low.deg,_,_,W,by omega,ok,?_⟩
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨st,pr⟩,al⟩,bi⟩,ra,sl,bu⟩ := v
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
  have pos : 0 ≤ factor (k+1) (m+2) (a.amount t) a.low.deg *
      moment k m a.low.deg := by
    have hh := ok.free
    exact mul_nonneg (by unfold factor; positivity) (moment_positive k m _).le
  rw [show Prophet58.scale k m = Affine.size (k+1) (m+2) by
    unfold Prophet58.scale Affine.size
    rw [show (k:ℝ)+m+3=(k+1:ℝ)+(m+2:ℝ) by ring]]
  rw [mul_left_comm (factor _ _ _ _)]
  apply le_trans (add_le_add w ((mul_le_mul_of_nonneg_right y pos).trans
    (mul_le_mul_of_nonneg_left (z.trans b) (by positivity))))
  rw [mul_left_comm _ a.band.scaleX,← mul_add]
  exact pricing sl bu sz dp l e

end
end Invoice
end Prophet58.Support
