import Prophet58.Payoff
import Mathlib.Tactic.LinearCombination

/-! A discrete bound for the chordal error of the expected capped count.
The difference of two successive caps is a binomial tail. -/
namespace Prophet58.Ticket
noncomputable section
open Set Beta
set_option maxHeartbeats 900000

def tail (u : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => u * tail u n k + (1-u) * tail u n (k+1)

variable {a b p t : ℝ}

theorem first (u : ℝ) (n : ℕ) : tail u n 0 = 1 := by simp [tail]

theorem step (u : ℝ) (n k : ℕ) :
    tail u (n+1) (k+1) = u*tail u n k+(1-u)*tail u n (k+1) := by rw [tail]

theorem count (u : ℝ) (n k : ℕ) :
    capped u (n+1) (k+1) = u*(1+capped u n k)+(1-u)*capped u n (k+1) := by rw [capped]

theorem empty (u : ℝ) (n : ℕ) : capped u n 0 = 0 := by cases n <;> rfl

theorem bounds (h : b ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    0 ≤ tail b n k ∧ tail b n k ≤ 1 := by
  induction n generalizing k with
  | zero => cases k <;> simp [tail]
  | succ n ih =>
    cases k with
    | zero => simp [tail]
    | succ k =>
      rw [tail]
      have u := ih k
      have v := ih (k+1)
      have z := sub_nonneg.mpr h.2
      exact ⟨add_nonneg (mul_nonneg h.1 u.1) (mul_nonneg z v.1),
        (add_le_add (mul_le_of_le_one_right h.1 u.2)
          (mul_le_of_le_one_right z v.2)).trans_eq (by ring)⟩

theorem less (h : b ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    tail b n (k+1) ≤ tail b n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [tail]
  | succ n ih =>
    cases k with
    | zero => rw [first b (n+1)]; exact (bounds h _ _).2
    | succ k =>
      rw [step b n (k+1),step b n k]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih k) h.1)
        (mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr h.2))

theorem more (h : b ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    tail b n k ≤ tail b (n+1) k := by
  cases k with
  | zero => simp [tail]
  | succ k =>
    rw [step b n]
    linarith only [mul_le_mul_of_nonneg_left (less h n k) h.1]

theorem marginal (u : ℝ) (n k : ℕ) :
    capped u n (k+1) - capped u n k = tail u n (k+1) := by
  induction n generalizing k with
  | zero => simp [capped,tail]
  | succ n ih =>
    cases k with
    | zero =>
      rw [count,step,first,← ih 0]
      simp only [empty]
      ring
    | succ k =>
      rw [count u n (k+1),count u n k,step,← ih k,← ih (k+1)]
      ring

theorem times_tail (h : b ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    k * tail b n k ≤ capped b n k := by
  induction k with
  | zero => cases n <;> simp [capped]
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith only [ih,marginal b n k,
      mul_le_mul_of_nonneg_left (less h n k) (Nat.cast_nonneg (α:=ℝ) k)]

theorem move (h : b ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) (hab : a ≤ b) (n k : ℕ) :
    0 ≤ tail b n k-tail a n k ∧
    tail b n k-tail a n k ≤ n*(b-a)*tail b n (k-1) := by
  have u := sub_nonneg.mpr hab
  have ha0 := ha.1
  have ha' := sub_nonneg.mpr ha.2
  induction n generalizing k with
  | zero => cases k <;> simp [tail]
  | succ n ih =>
    cases k with
    | zero =>
      rw [first b,first a,sub_self]
      exact ⟨le_rfl, by positivity⟩
    | succ k =>
      obtain ⟨g,r⟩ := ih k
      obtain ⟨p,s⟩ := ih (k+1)
      have e : tail b (n+1) (k+1) - tail a (n+1) (k+1) =
          a*(tail b n k-tail a n k)+(1-a)*(tail b n (k+1)-tail a n (k+1))+
          (b-a)*(tail b n k-tail b n (k+1)) := by rw [step,step a]; ring
      rw [e,Nat.succ_sub_one,Nat.cast_succ]
      refine ⟨add_nonneg (add_nonneg (mul_nonneg ha.1 g) (mul_nonneg ha' p))
        (mul_nonneg u (sub_nonneg.mpr (less h n k))),?_⟩
      rw [Nat.succ_sub_one] at s
      have w : a*tail b n (k-1)+(1-a)*tail b n k ≤ tail b (n+1) k := by
        cases k with
        | zero => simp only [Nat.zero_sub,tail]; linarith
        | succ k =>
          rw [Nat.succ_sub_one,step b n]
          linarith only [mul_le_mul_of_nonneg_left (less h n k) u]
      have z : tail b n k-tail b n (k+1) ≤ tail b (n+1) k :=
        (sub_le_self _ (bounds h _ _).1).trans (more h _ _)
      linear_combination a*r + (1-a)*s + ((n:ℝ)*(b-a))*w + (b-a)*z

end
end Prophet58.Ticket
