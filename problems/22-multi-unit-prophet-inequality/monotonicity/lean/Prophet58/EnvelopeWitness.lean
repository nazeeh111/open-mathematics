import Prophet58.EnvelopeSeparation
import Prophet58.EnvelopeRoot

/-! Guarantee a crossing of the target by ordinary three-point output laws. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Set Threshold Beta

variable {k m M : ℕ}

def middle (m M : ℕ) (c : ℝ) := 1+(1-rate m M)*c
def cut (m M : ℕ) (c : ℝ) := (1-rate m M*c)/middle m M c

theorem middle_ge (h : m < M) (d : Mass) : 1 ≤ middle m M d.c :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (rate_lt h).le) d.pos.le)

theorem cut_balance (h : m < M) (d : Mass) :
    middle m M d.c * cut m M d.c + rate m M*d.c = 1 := by
  have ha := zero_lt_one.trans_le (middle_ge h d)
  rw [cut,mul_div_cancel₀ _ ha.ne']
  ring

theorem cut_range (h : m < M) (d : Mass) :
    cut m M d.c ∈ Ioo (0:ℝ) 1 := by
  have b : rate m M*d.c < 1 :=
    (mul_lt_mul_of_pos_right (rate_lt h) d.pos).trans (by linarith only [d.pos,d.small])
  have p := mul_pos (rate_pos m M) d.pos
  have v := middle_ge h d
  have ha := zero_lt_one.trans_le v
  unfold cut
  exact ⟨div_pos (sub_pos.mpr b) ha, (div_lt_iff₀ ha).mpr (by linarith only [v,p])⟩

theorem high_end (h : m < M) (d : Mass) (k : ℕ) :
    prophet d.law (k+m+2) (k+1) <
      middle m M d.c*capped (cut m M d.c) (k+M+2) (k+1) +
        rate m M*d.c*((k+M+2:ℕ):ℝ) := by
  let z := (1-rate m M)*d.c
  have zpos : 0 ≤ z := mul_nonneg (sub_nonneg.mpr (rate_lt h).le) d.pos.le
  have hd : d.c < 1 := by linarith only [d.pos,d.small]
  have hs : 1-d.c ∈ unit := ⟨sub_nonneg.mpr hd.le,sub_le_self _ d.pos.le⟩
  have he : (1+z)*cut m M d.c = (1-d.c)+z := by
    have g := cut_balance h d
    unfold middle at g
    unfold z
    linarith only [g]
  have x := scaled_cap k M (Ioo_subset_Icc_self (cut_range h d)) hs zpos he
  have b := cap_longer hs (k+1) (show k+m+2 ≤ k+M+2 by omega)
  have t := cap_strict (k+1) (k+m+2) (by omega) d.pos hd.le
  have r := congrArg (fun u => u*d.c) (rate_eq m M)
  rw [d.layers]
  dsimp only at r
  push_cast at t ⊢
  unfold z at x
  unfold middle
  linarith only [x,b,t,r]

theorem low_end (h : m < M) (d : Mass) (k : ℕ)
    (hc : d.c < 1/(4*((k:ℝ)+2)))
    (p : (k:ℝ)+1+d.c*((k:ℝ)+1+1/2) < prophet d.law (k+m+2) (k+1)) :
    (k:ℝ)+1 < cut m M d.c * prophet d.law (k+m+2) (k+1) := by
  have cr := cut_range h d
  have hu : 1-d.c ≤ cut m M d.c := by
    have v := mul_le_mul_of_nonneg_right (middle_ge h d) (sub_nonneg.mpr cr.2.le)
    have e := cut_balance h d
    unfold middle at v e
    linarith only [v,e]
  have u : (k:ℝ)+1+1/2 ≤ (k:ℝ)+2 := by linarith
  have m1 := (lt_div_iff₀ (by positivity : 0 < 4*((k:ℝ)+2))).mp hc
  have t : d.c*((k:ℝ)+1+1/2) < 1/2 := by
    linarith only [m1,mul_le_mul_of_nonneg_left u d.pos.le]
  have b : 0 < prophet d.law (k+m+2) (k+1) :=
    d.law.positive.trans_le (prophet_min d.law (k+m+1) k)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hu b.le)
  have l := mul_lt_mul_of_pos_left p (d.pos.trans d.small)
  linarith only [l,mul_lt_mul_of_pos_left t d.pos]

end
end Prophet58.CurveTransfer
