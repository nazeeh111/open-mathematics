import Comparison.Truncated
import Prophet58.BoundarySeparator
import Prophet58.ChannelYoung

/-! Exact integers for a pair of binomial comparisons at a common
rational cutoff. The second one bounds the unpaid part of a power
moment. The accumulator avoids the binary recursion for binomial
coefficients and makes no floating-point decisions. -/
namespace Prophet58.Channel
open Set Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

def terms (n a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | i+1 =>
    let t := terms n a b i
    (t.1*(n-i)/(i+1),t.2 + a^i*b^(n-i)*t.1)

theorem entries (n a b i : ℕ) :
    (terms n a b i).1 = n.choose i ∧
    (terms n a b i).2 = ∑ q ∈ Finset.range i, a^q*b^(n-q)*n.choose q := by
  induction i with
  | zero => simp [terms]
  | succ i ih =>
    simp only [terms,ih.1,ih.2,Finset.sum_range_succ]
    rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]
    exact ⟨rfl,trivial⟩

structure Cut where
  a : ℕ
  b : ℕ
  credit : ℕ

def Cut.ok (c : Cut) (k m j rate lo loss : ℕ) : Bool :=
  let n := k+m+3
  let den := (c.a+c.b)^n
  decide (0 < c.a+c.b ∧ c.credit ≤ S ∧ j ≤ m+1 ∧
    (m+2)*rate*(terms n c.a c.b (k+1)).2*S ≤ lo*loss*den ∧
    c.credit*den ≤ S*(terms n c.a c.b (k+j+2)).2)

noncomputable section
variable {k m j a b n i rate lo loss : ℕ} {c : Cut}

theorem scaled (u : 0 < a+b) (l : i ≤ n) :
    ((terms n a b i).2:ℝ) / ((a+b:ℕ):ℝ)^n =
      Geom.short (1-(a:ℝ)/((a+b:ℕ):ℝ)) n i := by
  have d : 0 < ((a+b:ℕ):ℝ) := Nat.cast_pos.mpr u
  have y : 1-(a:ℝ)/((a+b:ℕ):ℝ) = (b:ℝ)/((a+b:ℕ):ℝ) := by
    rw [eq_div_iff d.ne',sub_mul,div_mul_cancel₀ _ d.ne',one_mul,Nat.cast_add]
    ring
  rw [Geom.short,(entries n a b i).2,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q hq
  have h : q ≤ n := (Finset.mem_range.mp hq).le.trans l
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,sub_sub_cancel,y,
    div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.add_sub_of_le h]
  ring

def Cut.point (c : Cut) : ℝ := c.a / ((c.a+c.b:ℕ):ℝ)

theorem Cut.tests (v : c.ok k m j rate lo loss = true) :
    c.point ∈ Icc (0:ℝ) 1 ∧ c.credit ≤ S ∧ j ≤ m+1 ∧
    ((m:ℝ)+2)*(rate/(S:ℝ))*Calibration.betaTail k (m+2) c.point ≤
      (lo:ℝ)/(S:ℝ)*(loss/S) ∧
    c.credit/(S:ℝ) ≤ Calibration.betaTail (k+j+1) (m+1-j) c.point := by
  simp only [ok,decide_eq_true_eq] at v
  obtain ⟨e,cr,jl,upper,lower⟩ := v
  have p : 0 < ((c.a+c.b:ℕ):ℝ) := Nat.cast_pos.mpr e
  have s := S_pos
  let n := k+m+3
  have g : 0 < ((c.a+c.b:ℕ):ℝ)^n := pow_pos p _
  have v1 : Calibration.betaTail k (m+2) c.point =
      ((terms n c.a c.b (k+1)).2:ℝ) / ((c.a+c.b:ℕ):ℝ)^n := by
    rw [Geom.beta_binomial,show k+(m+2)+1=n by unfold n; omega]
    exact (scaled e (by unfold n; omega)).symm
  have v2 : Calibration.betaTail (k+j+1) (m+1-j) c.point =
      ((terms n c.a c.b (k+j+2)).2:ℝ) / ((c.a+c.b:ℕ):ℝ)^n := by
    rw [Geom.beta_binomial,show k+j+1+(m+1-j)+1=n by unfold n; omega]
    exact (scaled e (by unfold n; omega)).symm
  rw [v1,v2]
  refine ⟨⟨div_nonneg (by positivity) p.le,(div_le_one p).mpr (by
    exact_mod_cast Nat.le_add_right c.a c.b)⟩,cr,jl,?_,?_⟩
  · have a := (Nat.cast_le (α:=ℝ)).mpr upper
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add] at a
    rw [← mul_div_assoc ((m:ℝ)+2) (rate:ℝ) (S:ℝ),div_mul_div_comm,div_mul_div_comm,
      div_le_div_iff₀ (mul_pos s g) (mul_pos s s)]
    unfold n
    simp only [Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_right a s.le]
  · rw [div_le_div_iff₀ s g]
    rw [mul_comm _ (S:ℝ)]
    exact_mod_cast lower

theorem Cut.sound (C : Calibration k m) (v : c.ok k m j rate lo loss = true)
    (r : val (k+1) (k+m+3) ≤ rate/(S:ℝ))
    (d : (lo:ℝ)/(S:ℝ)*(loss/S) < deficit C.t) :
    C.p ≤ c.point ∧
    sumFee (pay j) C.t ≤ (rate/(S:ℝ))*moment k m j * (1-c.credit/(S:ℝ)) := by
  obtain ⟨x,g,jl,u,h⟩ := Cut.tests v
  have y := C.support
  have vv : 0 ≤ val (k+1) (k+m+3) :=
    val_lower (fun L => div_nonneg (online_nonnegative _ _ _)
      (L.positive.le.trans (prophet_min L _ _)))
  have t : C.p ≤ c.point := by
    by_contra! a
    have f := mul_le_mul_of_nonneg_left
      (Affine.tail_anti (k:=k) (m:=m+2) x.1 a.le y.2.le)
      (mul_nonneg (show (0:ℝ) ≤ m+2 by positivity) vv)
    have l := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ m+2 by positivity))
      (Affine.tail_nonneg (k:=k) (m:=m+2) x)
    rw [C.exact_deficit,C.tail_identity] at d
    exact (not_lt_of_ge (f.trans (l.trans u))) d
  have t2 := h.trans (Affine.tail_anti y.1.le t x.2)
  have m0 := (moment_positive k m j).le
  have a : 0 ≤ 1 - c.credit/(S:ℝ) :=
    sub_nonneg.mpr ((div_le_one S_pos).mpr (Nat.cast_le.mpr g))
  refine ⟨t,(pay_truncated C jl).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left t2 1) (mul_nonneg vv m0)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r m0) a)

#print axioms Cut.sound
end
end Prophet58.Channel
