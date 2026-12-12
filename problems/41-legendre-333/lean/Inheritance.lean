import BinaryPeriod
import Common

/-! Reflection forces the reflected word to inherit every multiplier
of the other word, including when the axes require translations. -/
namespace Legendre.Binary
open Finset
noncomputable section
set_option maxRecDepth 8000

def pull (u : C) (x : R) : R := word (fun i => x (u*i))

@[simp] theorem pull_apply (u : C) (x : R) (i : C) :
    pull u x i = x (u*i) := word_apply _ _

theorem pull_mul {u : C} (hu : IsUnit u) (x y : R) :
    pull u (x*y) = pull u x * pull u y := by
  ext i
  rw [pull_apply,times,times]
  symm
  refine Fintype.sum_equiv (Units.mulLeft hu.unit) _ _ ?_
  intro j
  change pull u x j * pull u y (i-j) = x (↑hu.unit*j) * y (u*i-↑hu.unit*j)
  rw [hu.unit_spec,pull_apply,pull_apply,mul_sub]

theorem pull_rev (u : C) (x : R) : pull u (rev x) = rev (pull u x) := by
  ext i
  rw [pull_apply,rev_apply,rev_apply,pull_apply,mul_neg]

theorem pull_add (u : C) (x y : R) : pull u (x+y) = pull u x + pull u y := by
  ext i
  rw [pull_apply]
  change x (u*i)+y (u*i) = pull u x i + pull u y i
  rw [pull_apply,pull_apply]

theorem pull_one {u : C} (hu : IsUnit u) : pull u 1 = 1 := by
  ext i
  rw [pull_apply,← e_zero,e,AddMonoidAlgebra.single_apply,AddMonoidAlgebra.single_apply]
  have z : (0:C) = u*i ↔ (0:C) = i := by
    conv_lhs => lhs; rw [← mul_zero u]
    exact ⟨hu.mul_left_cancel,fun w => congrArg (u * ·) w⟩
  simp only [z]

theorem pull_signs {a : C → ℤ} {u : C} (h : Fixed a u) :
    pull u (signs a) = signs a := by
  ext i
  rw [pull_apply,signs,word_apply,word_apply]
  simp only [bit,neg,h i]

theorem eq_squares {x y : R} (h : x*x = y*y) : x=y := by
  have a : (x+y)*(x+y)=0 := by
    rw [mul_add,add_mul,add_mul,h,mul_comm y x]
    calc
      _ = (y*y+y*y)+(x*y+x*y) := by ac_rfl
      _ = 0 := by rw [twice,twice,zero_add]
  have b := sq_zero a
  exact add_right_cancel (b.trans (twice y).symm)

theorem fixed_inherit {a b : C → ℤ} (h : IsPair a b)
    (ha : Fixed a (-1)) {u : C} (hu : IsUnit u) (hb : Fixed b u) :
    Fixed a u := by
  have sym : rev (signs a) = signs a := by
    ext i
    rw [rev_apply]
    simp only [signs,word_apply,bit,neg,show a (-i)=a i by simpa using ha i]
  have g : pull u G = G := by
    ext i
    rw [pull_apply,G_apply,G_apply]
  have d := (data_of_pair h).2.2
  rw [sym] at d
  have v := congrArg (pull u) d
  rw [pull_add,pull_mul hu,pull_mul hu,pull_rev,pull_signs hb,
      pull_add,pull_one hu,g,← d] at v
  have aeq := eq_squares (add_right_cancel v)
  intro i
  have q := congrArg (fun t : R => t i) aeq
  change pull u (signs a) i = signs a i at q
  rw [pull_apply,signs,word_apply,word_apply] at q
  rcases (h.1 (u*i)).1 with h1|h1 <;> rcases (h.1 i).1 with h2|h2 <;>
    norm_num [bit,neg,h1,h2] at q ⊢

theorem reflection_inherits {a b : C → ℤ} (h : IsPair a b)
    (ha : Multiplier a (-1)) {u : C} (hu : IsUnit u) (hb : Multiplier b u) :
    Multiplier a u := by
  have minus : IsUnit (-1 : C) := isUnit_one.neg
  exact (center_equiv hu h.2.1).mpr
    (fixed_inherit (shifted_pair h) ((center_equiv minus h.2.1).mp ha) hu
      ((center_equiv hu h.2.2.1).mp hb))

end
end Legendre.Binary
