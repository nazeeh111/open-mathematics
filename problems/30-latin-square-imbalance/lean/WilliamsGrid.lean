import Fold

/-! # Two exact distances before deleting rank b

We use the representative of the Williams ordering in which the first b
nonzero arguments are the integers 1,...,b in some order. On the circle
of circumference 4p the odd radius is twice the full rank plus one.
-/

namespace Balance.Fold
open Finset
variable {p : ℕ}

lemma slope_one (p : ℕ) : InvertibleSlope p 1 :=
  ⟨1, by rw [one_mul]⟩

lemma slope_minus {a : ℤ} (h : InvertibleSlope p a) : InvertibleSlope p (-a) := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [neg_mul_neg]; exact hl⟩

lemma slope_two (hp : p % 6 = 5) : InvertibleSlope p 2 := by
  refine ⟨((p : ℤ)+1)/2, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨-1, by omega⟩

lemma slope_three (hp : p % 6 = 5) : InvertibleSlope p 3 := by
  refine ⟨((p : ℤ)+1)/3, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨-1, by omega⟩

lemma slope_four (hp : p % 6 = 5) : InvertibleSlope p 4 := by
  obtain ⟨u, hu⟩ := slope_two hp
  refine ⟨u*u, ?_⟩
  simpa only [one_mul, show u*2*(u*2) = u*u*4 by ring] using hu.mul hu

def arg (b x : ℤ) := 4*x-(2*b+1)

def raw (p : ℕ) (b x : ℤ) := radius (4*p) (arg b x)

lemma raw_residue [NeZero p] (b u : ℤ) :
    raw p b (residue p u).val = raw p b u := by
  apply r_congr
  have h := residue_congr p u
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨z,hz⟩ := h
  refine ⟨z, ?_⟩
  unfold arg
  linear_combination 4*hz

/-- Sum of doubled absolute differences for multiplication by a. -/
def rawSum (p : ℕ) (b a : ℤ) :=
  ∑ x : Fin p, |raw p b x.val - raw p b (a*x.val)|

private lemma raw_expand (p : ℕ) [NeZero p] (b a : ℤ) :
    8*(p : ℤ)*rawSum p b a =
      2*(∑ x : Fin p, Q (4*p) (4*((1+a)*x.val+(-b-1))+2)) +
      2*(∑ x : Fin p, Q (4*p) (4*((1-a)*x.val+0)+0)) -
      (∑ x : Fin p, Q (4*p) (4*(2*x.val+(-b-1))+2)) -
      (∑ x : Fin p, Q (4*p) (4*((2*a)*x.val+(-b-1))+2)) := by
  have ht := NeZero.ne p
  unfold rawSum raw
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have e := distance (by omega : (0:ℤ)<4*p) (arg b x.val) (arg b (a*x.val))
  unfold arg at e ⊢
  convert e using 1 <;> ring_nf

lemma product_slope {a b : ℤ} (ha : InvertibleSlope p a)
    (hb : InvertibleSlope p b) : InvertibleSlope p (a*b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨x*y,?_⟩
  rw [show x*y*(a*b)=x*a*(y*b) by ring]
  simpa only [one_mul] using hx.mul hy

theorem raw_generic [NeZero p] (b a : ℤ) (ht : InvertibleSlope p 2)
    (ha : InvertibleSlope p a) (hu : InvertibleSlope p (1+a))
    (hv : InvertibleSlope p (1-a)) :
    3*rawSum p b a = 2*((p : ℤ)^2-1) := by
  have he := raw_expand p b a
  rw [grid_reindex p hu, grid_reindex p hv, grid_reindex p ht,
    grid_reindex p (product_slope ht ha)] at he
  have hs := grid_sum p 0 (by decide) (by decide)
  have hx : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  apply mul_left_cancel₀ hx
  linarith

theorem raw_two [NeZero p] (hp : p % 6 = 5) (b : ℤ) :
    3*rawSum p b 2 = 2*((p : ℤ)^2-1) := by
  exact raw_generic b 2 (slope_two hp) (slope_two hp)
    (by rw [show (1:ℤ)+2=3 by decide]; exact slope_three hp)
    (by rw [show (1:ℤ)-2= -1 by decide]; exact slope_minus (slope_one p))

theorem raw_minus [NeZero p] (htwo : InvertibleSlope p 2) (b : ℤ)
    (hb : 0 ≤ b) (ht : 2*b < p) :
    rawSum p b (-1) = 2*(p : ℤ)-2+4*b*(p-1-b) := by
  have hpos := NeZero.ne p
  have he := raw_expand p b (-1)
  rw [show (1:ℤ)+ -1=0 by decide, show (1:ℤ)- -1=2 by decide,
      show (2:ℤ)* -1= -2 by decide, grid_reindex p htwo,
      grid_reindex p htwo, grid_reindex p (slope_minus htwo)] at he
  have cq : Q (4*p) (4*(-b-1)+2) = (4*b+2)*(4*p-(4*b+2)) := by
    rw [show 4*(-b-1)+2 = -(4*b+2) by ring, q_neg (by omega), q_closed (by omega) (by omega)]
  simp only [zero_mul, zero_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, cq] at he
  have h₀ := grid_sum p 0 (by decide) (by decide)
  have h₂ := grid_sum p 2 (by decide) (by decide)
  have hx : (p : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hx
  linarith

end Balance.Fold
