import Prophet58.BoundaryPay
import Prophet58.BoundaryWeight

/-! The free test quantifies over all finite selection budgets and
every cutoff on the lower side of the proposed separator. -/
namespace Prophet58.Affine.Grid
noncomputable section
open Calibration
set_option maxHeartbeats 700000

def Sufficient (k M : ℕ) : Prop :=
  ∀ p, Eligible k M p → ∀ j, sSup (Gate.attainable j (M-2) p) ≤ allowed k M

def Obstruction (k M : ℕ) : Prop :=
  (k=4 ∧ 15 ≤ M) ∨ (k=5 ∧ M=17)

variable {m k l r q c : ℕ} {p : ℝ}

theorem free_upper (h : Chart (m+1) q c) (hp : p ≤ q/(P:ℝ))
    (v : Eligible k (m+2) p) (e : c/(S:ℝ) ≤ allowed k (↑(m+2:ℕ):ℝ)) (j : ℕ) :
    sSup (Gate.attainable j m p) ≤ allowed k (↑(m+2:ℕ):ℝ) := by
  obtain ⟨u,hu,eq,ok,root⟩ := h
  rw [← eq] at hp
  refine csSup_le (Gate.finite_bound j m v.1 v.2.1.le).1 ?_
  intro z hz
  exact (Data.pay ok (m:=m) (j:=j) (by omega) hp v.2.1 hz).trans
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr root) Spos.le).trans e)

theorem block_suffices (hm : 4 ≤ m+2) (a : Block (m+2) l r) (hl : l ≤ k)
    (hr : k ≤ r) : Sufficient k (m+2) := by
  obtain ⟨i,K,h,d,z,u,lo,hi,hv⟩ := a _ hl hr
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hi',price⟩,scale⟩,floor⟩,beta⟩,len⟩,top⟩,grid⟩ := hv
  have lost := estimate_cost (by omega) hm lo price scale floor
  intro p v j
  rw [Nat.add_sub_cancel]
  exact free_upper (m:=m) (k:=k) (q:=u.q) (c:=h) ⟨u,by omega,rfl,grid,top⟩ (weight_cap (by omega) hi v lost beta)
    v (margin_all (by omega) lo hm price) j

theorem span_suffices (hm : 4 ≤ m+2) (a : Span (m+2) l 0) (hl : l ≤ k) :
    Sufficient k (m+2) := by
  obtain ⟨i,K,q,c,lo,hi,hv,grid⟩ := a _ hl (Or.inl rfl)
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨low,mar⟩,pr⟩ := hv
  have hh := margin_all (by omega) lo hm mar
  have hpos := size_pos (Nat.cast_pos.mpr (by omega : 0 < k))
    (Nat.cast_pos.mpr (by omega : 0 < m+2))
  have lost : c/(S:ℝ) < Moment.estimate k (↑(m+2:ℕ):ℝ) := by
    unfold allowed at hh
    linarith only [hh,hpos]
  intro p v j
  rw [Nat.add_sub_cancel]
  have hcut : p ≤ q/(P:ℝ) := by
    by_cases h : K=0
    · simp only [price,if_pos h,decide_eq_true_eq] at pr
      rw [pr,div_self Ppos.ne']
      exact v.2.1.le
    simp only [price,if_neg h,Bool.and_eq_true,decide_eq_true_eq] at pr
    have paid := integral_price (K-1) (m+2) q c pr.1 pr.2
    apply le_of_not_gt
    intro more
    have cmp := tail_mono (m:=m+2)
      (Nat.sub_le_sub_right (hi.resolve_left h) 1) (p:=p) ⟨v.1,v.2.1.le⟩
    have inc := cmp.trans (tail_anti (div_nonneg (Nat.cast_nonneg _) Ppos.le) (le_of_lt more) v.2.1.le)
    have g : 0 ≤ betaTail (k-1) (m+2) p := tail_nonneg ⟨v.1,v.2.1.le⟩
    have d := (div_nonneg (Nat.cast_nonneg _) Spos.le).trans lost.le
    have e : 1-Moment.estimate k (↑(m+2:ℕ):ℝ)/k ≤ 1 :=
      sub_le_self _ (div_nonneg d (Nat.cast_nonneg _))
    apply not_lt.mpr paid
    have vt := v.2.2
    rw [mul_assoc] at vt
    exact (lost.trans_le vt).trans_le (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left g e).trans inc) (Nat.cast_nonneg _))
  rw [show m+2-1=m+1 by omega] at grid
  exact free_upper grid hcut v hh j

end
end Prophet58.Affine.Grid
