import Prophet58.MarginDebit
import Prophet58.MarginAdjacent
import Prophet58.MarginRate

/-! Interpolation of a single paid endpoint, including the terminal
column. There is a genuine interval of allowed actions. -/
namespace Prophet58.Margin.Offer
noncomputable section
open Set Affine Affine.Grid
set_option maxHeartbeats 750000

def coupon (a s p : ℝ) := s*hinge a p

variable {M : ℕ} {D E : Samples} {a q p s : ℝ}

theorem permit (ha : 0 < a) (hl : a ≤ p) (hr : p ≤ q) (hq : q < 1) (hs : 0 ≤ s)
    (h : row M D E a q (coupon a s q)) : legal M D E p (coupon a s p) := by
  intro x c hx hxp
  obtain ⟨G,hg,g,j,k⟩ := h.2 hx
  have ok : guard M p x G := by
    rcases g with rfl|f
    · exact at_one M hxp
    exact f.expand le_rfl le_rfl hl
  have h1 := (hl.trans hr).trans_lt hq
  have low := j.tested h.1 hx le_rfl hg h1 ha le_rfl le_rfl
  have nn : 0 ≤ coupon a s q := mul_nonneg hs (le_max_left _ _)
  have high := k.tested h.1 hx nn hg h1 (ha.trans_le (hl.trans hr)) le_rfl le_rfl
  obtain ⟨t,ht,e⟩ := Menu.weights hl hr
  have cap : mix t 0 (coupon a s q) ≤ coupon a s p := by
    simp only [coupon,hinge,max_eq_right (sub_nonneg.mpr hl),
      max_eq_right (sub_nonneg.mpr (hl.trans hr))]
    rw [e]
    unfold mix
    exact le_of_eq (by ring)
  have f := interpolate_test low high ht e cap h1.le
  have r := lower_coefficient hx f h1 (ha.le.trans hl) (hr.trans hq.le) hl
  exact ⟨G,ok.2,fun l t _ => r.holds l t⟩

variable {d : Data} {v u : ℕ}

theorem equiv (h : d.a ≤ v) :
    (debit d.a v u:ℝ)/S = coupon d.low (u/1000) (v/(P:ℝ)) := by
  have l : d.low ≤ v/(P:ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr h) Ppos.le
  rw [coupon,hinge,max_eq_right (sub_nonneg.mpr l),Data.low,debit,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]
  norm_num [P,S]
  ring

theorem pricing (h : table d v u = true) :
    Program (d.n+1) d.windows d.low (v/(P:ℝ)) (coupon d.low (u/1000)) := by
  have z := h
  simp only [table,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,ord⟩,top⟩,cert⟩,_⟩ := h
  simp only [Data.certificate,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hr,_⟩,ha⟩,_⟩,_⟩,_⟩,init⟩,_⟩,_⟩ := cert
  have pl : 0 < d.low := div_pos (Nat.cast_pos.mpr ha) Ppos
  have up : v/(P:ℝ) < 1 := (div_lt_one Ppos).mpr (Nat.cast_lt.mpr top)
  refine ⟨pl,div_le_div_of_nonneg_right (Nat.cast_le.mpr ord.le) Ppos.le,up,?_,
    fun _ _ _ => mul_nonneg (by positivity) (le_max_left _ _),
    d.start hr init, fun b hb => (read_table z hb).1,?_⟩
  · simp [coupon,hinge]
  intro b hb p hl hu
  apply permit pl hl hu up (by positivity)
  rw [← equiv ord.le]
  exact read_table z hb

theorem last_sample (d : Data) :
    (d.windows (d.n+1)).atMost (d.n+1:ℝ) (d.root/(S:ℝ)) := by
  rw [Data.windows,if_neg (Nat.not_succ_le_self _)]
  exact ⟨rfl,rfl⟩

end
end Prophet58.Margin.Offer
