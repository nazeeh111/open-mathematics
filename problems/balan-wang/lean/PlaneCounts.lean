import Complement

/-! A projection identity for parallel classes of lines.
The argument uses only their pair incidence, so works for any union
of affine planes with the same direction labels. The two one-sided
bounds are supplied by the rank argument, which is external to this file. -/

noncomputable section

namespace CriticalFrames.Parallel
open Finset

variable {X D L C : Type} [Fintype X] [Fintype D] [Fintype L] [Fintype C]
  [DecidableEq L] [DecidableEq X] [DecidableEq C]

def total (f : X → ℝ) (a : X → L) (l : L) : ℝ :=
  ∑ x, if a x = l then f x else 0

omit [DecidableEq X] in
theorem squares (f : X → ℝ) (a : X → L) :
    ∑ l, (total f a l)^2 = ∑ x, ∑ y, if a x = a y then f x * f y else 0 := by
  simp only [total, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (a y)]
  · simp [mul_comm]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

/-- Each distinct pair in a plane occurs in one common line.
A repeated point lies on one line of every direction. -/
theorem plane_energy (f : X → ℝ) (a : D → X → L) (cell : X → C) (p : ℝ)
    (inc : ∀ x y, (∑ d, if a d x = a d y then (1 : ℝ) else 0) =
          (if x=y then p else 0) + if cell x=cell y then 1 else 0) :
    ∑ d, ∑ l, (total f (a d) l)^2 =
       p * (∑ x, f x ^ 2) + ∑ c, (total f cell c)^2 := by
  simp only [squares]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have e : p * f x ^ 2 = ∑ y, (if x=y then p else 0) * (f x * f y) := by
    rw [sum_eq_single x]
    · simp [pow_two]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  rw [e, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  calc
    _ = (∑ d, if a d x = a d y then (1 : ℝ) else 0) * (f x * f y) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro d _
      split <;> simp
    _ = _ := by
      rw [inc,add_mul]
      split_ifs <;> ring

theorem excess (p s : ℝ) (hs : |s| ≤ p) :
    s^2 ≤ 1 + (p+1) * (max (s-1) 0 + max (-s-1) 0) := by
  rw [abs_le] at hs
  rcases le_total 1 s with h | h
  · rw [max_eq_left (by linarith : 0 ≤ s-1), max_eq_right (by linarith : -s-1 ≤ 0)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h)]
  rcases le_total s (-1) with v | v
  · rw [max_eq_right (by linarith : s-1 ≤ 0), max_eq_left (by linarith : 0 ≤ -s-1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr v)]
  rw [max_eq_right (by linarith : s-1 ≤ 0),max_eq_right (by linarith : -s-1 ≤ 0)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr v)]

/-- At least one direction must have a large positive or negative excess.
The two sums below are twice the corresponding column count deficits. -/
theorem parallel_loss (f : X → ℝ) (a : D → X → L) (cell : X → C)
    (p b h : ℝ) (hp : 1 ≤ p) (hc : (Fintype.card C : ℝ) = h)
    (hd : (Fintype.card D : ℝ) = p+1)
    (hl : (Fintype.card L : ℝ) = h*p)
    (hx : (Fintype.card X : ℝ) = h*p^2)
    (unit : ∀ x, (f x)^2=1)
    (odd : ∀ c, 1 ≤ (total f cell c)^2)
    (size : ∀ d l, |total f (a d) l| ≤ p)
    (inc : ∀ x y, (∑ d, if a d x = a d y then (1 : ℝ) else 0) =
          (if x=y then p else 0) + if cell x=cell y then 1 else 0)
    (hi : ∀ d, ∑ l, max (total f (a d) l - 1) 0 ≤ 2*b)
    (lo : ∀ d, ∑ l, max (-(total f (a d) l) - 1) 0 ≤ 2*b) :
    h*(p-1)^2 ≤ 4*(p+1)*b := by
  have u (d : D) :
      ∑ l, (total f (a d) l)^2 ≤ h*p + (p+1) * (4*b) := by
    refine (sum_le_sum (s:=univ) (fun l _ => excess p (total f (a d) l) (size d l))).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_add_distrib]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,hl]
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (by linarith only [hi d,lo d]) (by linarith only [hp])
  have e := sum_le_sum (s:=univ) (fun d _ => u d)
  rw [plane_energy f a cell p inc] at e
  have v := sum_le_sum (s:=univ) (fun c _ => odd c)
  simp only [unit,sum_const,card_univ,nsmul_eq_mul,mul_one,hx,hd,hc] at e v
  apply le_of_mul_le_mul_left _ (by linarith : 0 < p+1)
  linarith only [v,e]

#print axioms CriticalFrames.Parallel.plane_energy
#print axioms CriticalFrames.Parallel.parallel_loss

end CriticalFrames.Parallel
