import Direct.ExplainFill

/-! Uniform finite averages for the randomized walk. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

variable {I : Type} [Fintype I]

/-- Uniform expectation on the Boolean cube of I. -/
def mean (f : Finset I → ℚ) := (∑ X, f X) / (size I : ℚ)

def ind (P : Prop) : ℚ := if P then 1 else 0

def prob (P : Finset I → Prop) := mean fun X => ind (P X)

theorem size_pos (I : Type) [Fintype I] : (0:ℚ) < size I := by
  exact_mod_cast (Fintype.card_pos : 0 < size I)

theorem mean_mono {f g : Finset I → ℚ} (h : ∀ X, f X ≤ g X) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (size_pos I).le

theorem mean_const (c : ℚ) : mean (fun _ : Finset I => c) = c := by
  unfold mean
  rw [sum_const,card_univ,nsmul_eq_mul,div_eq_iff (size_pos I).ne']
  exact mul_comm _ _

theorem mean_add (f g : Finset I → ℚ) :
    mean (fun X => f X + g X) = mean f + mean g := by
  rw [mean,sum_add_distrib,add_div]
  rfl

theorem mean_sub (f g : Finset I → ℚ) :
    mean (fun X => f X - g X) = mean f - mean g := by
  rw [mean,sum_sub_distrib,sub_div]
  rfl

theorem mean_scale (c : ℚ) (f : Finset I → ℚ) :
    mean (fun X => c * f X) = c * mean f := by
  rw [mean,← mul_sum,mul_div_assoc]
  rfl

theorem mean_right (c : ℚ) (f : Finset I → ℚ) :
    mean (fun X => f X * c) = mean f * c := by
  unfold mean
  rw [← sum_mul]
  ring

theorem prob_pos (P : Finset I → Prop) : 0 ≤ prob P := by
  rw [← mean_const (I := I) 0]
  exact mean_mono (fun i => by unfold ind; split <;> norm_num)

theorem prob_le_one (P : Finset I → Prop) : prob P ≤ 1 := by
  rw [← mean_const (I := I) 1]
  exact mean_mono (fun i => by unfold ind; split <;> norm_num)

theorem prob_mono {P Q : Finset I → Prop} (h : ∀ X, P X → Q X) :
    prob P ≤ prob Q := by
  apply mean_mono
  intro i
  by_cases k : P i
  · simp [ind,k,h i k]
  by_cases j : Q i <;> norm_num [ind,k,j]

theorem prob_union (P Q : Finset I → Prop) :
    prob (fun X => P X ∨ Q X) ≤ prob P + prob Q := by
  unfold prob
  rw [← mean_add]
  apply mean_mono
  intro i
  by_cases k : P i <;> by_cases j : Q i <;> norm_num [ind,k,j]

theorem prob_eq (P : Finset I → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card : ℚ) / size I := by
  have a (i) : ind (P i) = (if P i then (1:ℚ) else 0) := by
    by_cases hi : P i <;> simp [ind,hi]
  simp only [prob,mean,a,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem frequent {P : Finset I → Prop} [DecidablePred P] {d : ℕ}
    (many : size I ≤ (univ.filter P).card * 2^d) : 1 ≤ prob P * 2^d := by
  rw [prob_eq,div_mul_eq_mul_div,le_div_iff₀ (size_pos I),one_mul]
  exact_mod_cast many

end Walk

end Direct.Explain
