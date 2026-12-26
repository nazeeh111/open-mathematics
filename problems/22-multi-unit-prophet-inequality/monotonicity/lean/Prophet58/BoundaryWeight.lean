import Prophet58.BoundaryBoard
import Prophet58.AffineSpan

/-! The cutoff constraint left after substituting the lower estimate
for the stopped loss. The test uses a mixed corner of an interval. -/
namespace Prophet58.Affine.Grid
noncomputable section
open Calibration
set_option maxHeartbeats 900000

def Eligible (k M : ℕ) (p : ℝ) : Prop :=
  0 ≤ p ∧ p < 1 ∧ Moment.estimate k M ≤
    M*(1-Moment.estimate k M/k)*betaTail (k-1) M p

variable {K k M l q h d z : ℕ} {p : ℝ}

private theorem weighted {u v w t a b : ℝ} (hu : 0 < u) (hw : 0 < w) (ha : 0 < a)
    (m : ℝ) (e : b=a*(1-t))
    (r : m*u*w*a+m*v*b ≤ u*v*a+m*v*a+m*u*w*b) :
    m*(1-v/w/u)*t ≤ v/w := by
  rw [e] at r
  have hd : 0 < u*w*a := by positivity
  apply le_of_mul_le_mul_right _ hd
  have eq : (m*(1-v/w/u)*t)*(u*w*a)=m*(u*w-v)*a*t := by field_simp; ring
  rw [eq,show v/w*(u*w*a)=u*v*a by field_simp; ring]
  linarith only [r]

theorem weight_cap (hk : 1 ≤ k) (hi : k ≤ K) (v : Eligible k M p)
    (lost : z/(S:ℝ) < Moment.estimate k M)
    (check : weightedTail K M q z = true) : p ≤ q/(P:ℝ) := by
  simp only [weightedTail,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨hq,hz⟩,f⟩ := check
  have ro : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have cast : (k:ℝ) ≤ K := by exact_mod_cast hi
  have t := weighted (ro.trans_le cast) Spos (positive_den (K-1) M) (v:=z) (M:ℝ)
    (exact_mass _ _ q hq) (by exact_mod_cast f)
  have nonneg : 0 ≤ 1-z/(S:ℝ)/K := by
    rw [sub_nonneg,div_le_one (ro.trans_le cast),div_le_iff₀ Spos]
    exact_mod_cast hz
  have mono : z/(S:ℝ)/K ≤ Moment.estimate k M/k :=
    (div_le_div_of_nonneg_left (by have := Spos; positivity) ro cast).trans
      (div_le_div_of_nonneg_right lost.le ro.le)
  by_contra! h
  have inc := tail_mono (m:=M) (Nat.sub_le_sub_right hi 1)
    (p:=p) ⟨v.1,v.2.1.le⟩
  have anti := tail_anti (div_nonneg (Nat.cast_nonneg _) Ppos.le) h.le v.2.1.le (k:=K-1) (m:=M)
  have init : 0 ≤ betaTail (k-1) M p := tail_nonneg ⟨v.1,v.2.1.le⟩
  exact not_lt.mpr t ((lost.trans_le v.2.2).trans_le
    (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left mono _) (Nat.cast_nonneg _))
      (inc.trans anti) init (mul_nonneg (Nat.cast_nonneg _) nonneg)))

theorem floor_scale (hl : 0 < l) (hm : 0 < M)
    (test : (400*d)^2*(l+M) ≤ l*M*S^2) :
    d/(S:ℝ) ≤ size l M/400 := by
  have hl' := (Nat.cast_pos (α := ℝ)).mpr hl
  have hm' := (Nat.cast_pos (α := ℝ)).mpr hm
  have hs := Spos
  have r : (400*(d:ℝ))^2*(l+M:ℝ) ≤ l*M*(S:ℝ)^2 := by exact_mod_cast test
  rw [div_le_div_iff₀ hs (by norm_num : (0:ℝ) < 400)]
  have sq : (d*400:ℝ)^2 ≤ (size l M*S)^2 := by
    apply le_of_mul_le_mul_right _ (add_pos hl' hm')
    rw [mul_comm (d:ℝ),mul_pow (size l M),mul_right_comm _ ((S:ℝ)^2),size_sq hl' hm']
    exact r
  nlinarith only [sq,mul_nonneg (size_pos hl' hm').le hs.le]

theorem estimate_cost (hl : 0 < l) (hm : 4 ≤ M) (low : l ≤ k)
    (r : margin l M h = true) (f : (400*d)^2*(l+M) ≤ l*M*S^2)
    (a : z < h+d) : z/(S:ℝ) < Moment.estimate k M := by
  have b := margin_all hl low hm r
  unfold allowed at b
  have m : 0 < M := by omega
  have e := (floor_scale hl m f).trans
    (div_le_div_of_nonneg_right (size_mono (Nat.cast_pos.mpr hl)
      (Nat.cast_le.mpr low) (Nat.cast_pos.mpr m)) (by norm_num))
  have g := div_lt_div_of_pos_right ((Nat.cast_lt (α:=ℝ)).mpr a) Spos
  rw [Nat.cast_add,add_div] at g
  linarith only [e,b,g]

end
end Prophet58.Affine.Grid
