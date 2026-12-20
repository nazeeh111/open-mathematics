import Generic.Paired
import Generic.PairSpace
import Generic.Signed

/-! # The signed pairs and the weight at zero realize the four-dimensional equations -/

noncomputable section
namespace AJT.Weights.Path.Paired
open Finset

variable {z : ℝ} {b : ZMod 11} {u : Fin 5 → Fin 3 → ℝ} {w : Fin 5 → ℝ}
  (eq : C z 6 = C z 5) (h : ∀ i, pairing (M z b u i) w = 0)

def value (u : Fin 5 → Fin 3 → ℝ) (w : Fin 5 → ℝ) (z : ℝ)
    (b t : ZMod 11) (i j : Space) : ℝ :=
  ∑ a : Fin 5, ∑ f : Bool, w a * direction u (a,f) i * direction u (a,f) j *
    wave z (label (.inr (a,f)) * b + t)

include eq in
lemma left_side (u : Fin 5 → Fin 3 → ℝ) (w : Fin 5 → ℝ) (b t : ZMod 11)
    (i j : Fin 3) :
    value u w z b t (.inl i) (.inl j) = -(2 * block z b u w i j * wave z t) := by
  simp only [value,block,sum_mul, mul_sum, ← sum_neg_distrib]
  apply Fintype.sum_congr
  intro a
  simp only [Fintype.sum_bool,direction,Sum.elim_inl,label,Sum.elim_inr,if_true,
    Bool.false_eq_true,if_false,neg_mul]
  have add := signed_add eq (arg b a) t
  unfold arg at *
  linear_combination (w a * u a i * u a j) * add

include eq h in
lemma right_side (t : ZMod 11) :
    value u w z b t (.inr ()) (.inr ()) = 0 := by
  have e : ∑ a, wave z (arg b a) * w a = 0 := h 0
  rw [← show 2 * (∑ a, wave z (arg b a)*w a) * wave z t = 0 by rw [e,mul_zero,zero_mul]]
  simp only [value,mul_sum,sum_mul]
  apply Fintype.sum_congr
  intro a
  simp only [Fintype.sum_bool,direction,Sum.elim_inr,sign,label,if_true,
    Bool.false_eq_true,if_false,neg_mul]
  have add := signed_add eq (arg b a) t
  unfold arg at *
  linear_combination w a * add

include eq h in
lemma cross (i : Fin 3) (t : ZMod 11) : value u w z b t (.inl i) (.inr ()) = 0 := by
  have e : ∑ a, u a i * anti z (arg b a) * w a = 0 := by
    fin_cases i
    · exact h 1
    · exact h 2
    · exact h 3
  have H := odd_sum eq (arg b) (fun a => w a * u a i) (by
    rw [← e]
    apply Fintype.sum_congr
    intro a
    unfold anti
    ring) t
  rw [← H]
  unfold value
  apply Fintype.sum_congr
  intro a
  simp only [Fintype.sum_bool,direction,Sum.elim_inr, Sum.elim_inl,sign,label,
    if_true,Bool.false_eq_true,if_false,neg_mul,arg]
  ring

lemma val_comm (t : ZMod 11) (i j : Space) :
    value u w z b t i j = value u w z b t j i := by
  unfold value
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro f
  rw [mul_right_comm (w a)]

theorem factors (Ttest : ∀ j, 0 < pairing (T z b u j) w) :
    ∃ p q r : ℝ, ∃ g : Fin 3 → ℝ, (∀ i, 0 < g i) ∧
      ∀ i j, ∑ a, g a * tri p q r a i * tri p q r a j = block z b u w i j := by
  apply positive_three _ (block_symm z b u w)
  · exact dominant Ttest 0
  · have hl := dominant Ttest 1
    change |block z b u w 1 2| + |block z b u w 1 0| < _ at hl
    rw [add_comm,block_symm z b u w 1 0] at hl
    exact hl
  have hl := dominant Ttest 2
  change |block z b u w 2 0| + |block z b u w 2 1| < _ at hl
  rw [block_symm z b u w 2 0,block_symm z b u w 2 1] at hl
  exact hl

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

include eq in
theorem balance (H : Feasible (M z b u) (T z b u)) :
    Balanced (wave z) label (dirs u) b := by
  obtain ⟨x,hx,good⟩ := H
  obtain ⟨p,q,r,g,pos,dec⟩ := factors good
  let W : Slot → ℝ := Sum.elim (fun a => 2*g a) (fun a => x a.1)
  refine ⟨W,changed u p q r,?_,same _ _ _ _,?_⟩
  · rintro (a|⟨a,f⟩)
    · exact mul_pos zero_lt_two (pos a)
    exact weights_pos good a
  intro i j t
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ a, 2*g a * embed (tri p q r a) i * embed (tri p q r a) j *
    wave z (0*b+t)) + value u x z b t i j = 0
  rw [zero_mul,zero_add]
  rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩
  · rw [left_side eq, ← dec, add_neg_eq_zero]
    simp only [mul_sum,sum_mul]
    apply Fintype.sum_congr
    intro a
    simp only [embed,Sum.elim_inl]
    ring
  · simp [embed,cross eq hx]
  · rw [val_comm]
    simp [embed,cross eq hx]
  · simp [embed,right_side eq hx]

#print axioms balance
end AJT.Weights.Path.Paired
