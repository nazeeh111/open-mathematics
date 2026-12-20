import Direct.FanOutput

/-! Independent consumers of the finite formula conversion. -/

open Finset UniformBarrier Direct.Fan
open scoped Classical
noncomputable section
namespace CheckFans

theorem majority :
    ‖(3*tip^2-2*tip^3) - (3*(1-tip)^2-2*(1-tip)^3)‖^2 = 9 * 3 :=
  gap_majority

theorem switch :
    ‖tip * (1-(1-tip)^2) - (1-tip) * (1-tip^2)‖^2 = 4 * 3 :=
  gap_switch

theorem top (c k : ℕ) :
    ‖gap (c+1) (k+1) []‖ = (c.choose k : ℝ) :=
  gap_abs c k

theorem degree (s a c q : ℕ) (B : ℝ) (h : envelope s a c (q+1) B)
    (size : 2*q+1 ≤ c+s) (base : c = 0 → 2 ≤ B^2) (pos : 0 ≤ B) :
    (2:ℝ)^q ≤ B^2 :=
  block_cost h size base pos

theorem sides (s a c q w : ℕ) (B : ℝ)
    (ha : a ≤ s) (h : envelope s a c (q+1) B) (pos : 0 ≤ B)
    (cap : B^2 < (2:ℝ)^(w+1)) :
    a ≤ q + w + if c = 0 then 1 else 0 :=
  side_cost ha h pos cap

theorem product (s a q w : ℕ) (ps : List Pole) (N : ℝ)
    (size : 2*q+1 ≤ ps.length+s) (ha : a ≤ s)
    (vol : (2:ℝ)^w ≤ volume ps ^ 2)
    (pos : 0 ≤ N) (bottom : ps.length = 0 → 2 ≤ N^2)
    (full : ∀ xs ys zs ws, corner ps xs → corner ps ys →
      cube s a zs → cube s a ws →
      ‖pass (q+1) (xs++zs) - pass (q+1) (ys++ws)‖ ≤ 2*N) :
    (2:ℝ)^(weight a ps.length q + w) ≤ N^2 :=
  weight_product size ha vol pos bottom full

theorem numeric (a c q : ℕ) :
    (weight a c q = 0 → c ≠ 0 ∧ q = 0 ∧ a = 0) ∧
    (weight a c q ≠ 0 → q+1+a ≤ 5*weight a c q) :=
  weight_enough a c q

theorem rose (t : Rose) (ok : proper t) : (table t).good :=
  rose_sound ok

theorem reduction (r m : ℕ) :
    (2:ℚ)^r * (3/4:ℚ)^(3*(r+m)) ≤ (1/2:ℚ)^m :=
  cube_rate r m

variable {I : Type} [DecidableEq I] [Fintype I]

theorem comparator (t : UniformBarrier.Tree I) (P : Point I → ℂ)
    (aff : flat P) (run : realizes P t)
    (x : Point I) (ok : ∀ i, safe (x i)) :
    ‖P x‖ ≤ (t.leaves : ℝ) :=
  norm_lift t P aff run x ok

theorem discounted (a : Input I) (t : DT I) (h : fresh t) (n : ℕ) :
    ∑ x, stake a x n t ≤ scale I n :=
  average a h n

theorem clipping (a : Input I) (t : DT I) (r : ℕ) (h : fresh t)
    (c : ∀ x, count a x t ≤ r) (n : ℕ) :
    loss (trim n t) t ≤ 2^r * scale I n :=
  error_count h c n

theorem mixed (a : Input I) (t u : DT I) (z : Rose)
    (given : Fits a t z) (agree : ∀ x, t.run x = u.run x)
    (k : ℕ) (size : u.leaves ≤ 2^k) (m : ℕ) (e : ℚ) (acc : (1/2:ℚ)^m ≤ e) :
    let n := 3*(1+10*k+m)
    (trim n t).leaves ≤ 2^n ∧ loss (trim n t) u ≤ (Fintype.card (Input I) : ℚ) * e :=
  conversion given agree size m acc

theorem pure_case (a : Input I) (t : DT I) (b : Bool)
    (given : pureBlock a b t) (k m : ℕ) (e : ℚ) (acc : (1/2:ℚ)^m ≤ e) :
    let d := 3*(1+10*k+m)
    (trim d t).leaves ≤ 2^d ∧ loss (trim d t) t ≤ (Fintype.card (Input I) : ℚ) * e :=
  pure_conversion given k m acc

omit [Fintype I] in
theorem lift (a : Input I) (t : DT I) (z : Rose)
    (given : Fits a t z) : sound a t z :=
  semantics given

#print axioms majority
#print axioms switch
#print axioms top
#print axioms degree
#print axioms sides
#print axioms product
#print axioms numeric
#print axioms rose
#print axioms reduction
#print axioms comparator
#print axioms discounted
#print axioms clipping
#print axioms mixed
#print axioms pure_case
#print axioms lift

end CheckFans
