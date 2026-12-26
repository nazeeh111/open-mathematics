import Prophet58.MarginOffer
import Prophet58.AffineVerified

/-! Read the second endpoint of each certified sample using the same
affine columns and the same jump as at the free endpoint. -/
namespace Prophet58.Margin.Offer
noncomputable section
open Affine Affine.Grid

set_option maxHeartbeats 600000

theorem debit_bars {a b l r h v w c : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hl : (T:ℝ)*S*l ≤ a) (hr : (T:ℝ)*S*r ≤ b)
    (hit : w*a+v*b ≤ (v+w)*T*h+v*T*c) :
    w/T*l+v/T*(r-c/S) ≤ (v/T+w/T)*(h/S) := by
  have i := mul_le_mul_of_nonneg_left hl hw
  have j := mul_le_mul_of_nonneg_left hr hv
  have p := Tpos
  have q := Spos
  apply le_of_mul_le_mul_left _ (mul_pos p q)
  simp only [mul_add, mul_sub]
  field_simp
  rw [div_le_iff₀ p]
  linarith only [i,j,hit]

variable {d : Data} {i b q s : ℕ}

theorem paid (hr : 0 < d.R) (ha : d.a ≤ P) (hi : i ≤ d.last)
    (good : step d q s (d.row b) (d.row (b+1)) i = true) :
    stencil (d.samples (b+1)) (d.samples b) (d.x i) (d.val (b+1) i)
      ((1-d.low)*d.step i) (q/(P:ℝ)*d.step i) (debit d.a q s/(S:ℝ)) := by
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at good
  intro l t
  let w := q*read d.jumps i
  have eq : q/(P:ℝ)*d.step i = w/(T:ℝ) := by
    unfold w Data.step
    rw [Nat.cast_mul,Tdef]
    ring
  rw [d.widthL ha,eq]
  have bound := Nat.mul_le_mul_right T hi
  have a := clamped l hr ((Nat.sub_le _ _).trans bound) (left_dist hr i (d.left i))
  have e := clamped t hr (good.1.trans bound) (right_dist hr i w)
  unfold Data.val
  exact debit_bars (by positivity) (by positivity) a e (by exact_mod_cast good.2)

def row (M : ℕ) (D E : Samples) (a q c : ℝ) : Prop :=
  baseline D E ∧ ∀ ⦃x z : ℝ⦄, D.atMost x z →
    ∃ G, 0 ≤ G ∧ (G=1 ∨ guard M a x G) ∧
      stencil D E x z ((1-a)*G) (a*G) 0 ∧ stencil D E x z ((1-a)*G) (q*G) c

theorem read_table (h : table d q s = true) (hb : b < d.n+1) :
    row (d.n+1) (d.windows (b+1)) (d.windows b) d.low (q/(P:ℝ)) (debit d.a q s/(S:ℝ)) := by
  simp only [table,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨same,_⟩,_⟩,cert⟩,scanPaid⟩ := h
  simp only [Data.certificate,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hr,hn⟩,_⟩,ha⟩,_⟩,_⟩,_⟩,guards⟩,steps⟩ := cert
  refine ⟨(d.rows_ok hr hn ha.le guards steps b hb).base,?_⟩
  rw [Data.windows,Data.windows,if_pos (Nat.le_of_lt_succ hb)]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|bl
  · rw [if_neg (Nat.not_succ_le_self _)]
    rintro x z ⟨rfl,rfl⟩
    refine ⟨0,le_rfl,Or.inr (at_top _ _),?_,?_⟩ <;> intro l t <;> simp
  rw [if_pos (show b+1 ≤ d.n from bl)]
  rintro x z ⟨i,hi,rfl,rfl⟩
  have hstep := read_scan (read_scan steps bl) (Nat.lt_succ_of_le hi)
  have p := d.node_right hr ha.le hi hstep
  rw [show d.high=d.low by unfold Data.high Data.low; rw [same]] at p
  exact ⟨d.step i,div_nonneg (Nat.cast_nonneg _) Jpos.le,
    d.pass hn hr ha.le i (read_scan guards (Nat.lt_succ_of_le hi)),p,
    paid hr ha.le hi (read_scan (read_scan scanPaid bl) (Nat.lt_succ_of_le hi))⟩

end
end Prophet58.Margin.Offer
