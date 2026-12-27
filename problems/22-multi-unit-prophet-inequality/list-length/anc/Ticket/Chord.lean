import Ticket.Tail

/-! Relative error of linear interpolation of the capped count. -/
namespace Prophet58.Ticket
noncomputable section
open Set Beta
set_option maxHeartbeats 1500000
variable {a b p t : ℝ}

def pairs : ℕ → ℝ
  | 0 => 0
  | n+1 => pairs n + n

theorem pairs_nn (n : ℕ) : 0 ≤ pairs n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pairs]; positivity

theorem pairs_eq (n : ℕ) : 2 * pairs n = (n:ℝ)*((n:ℝ)-1) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih => rw [pairs,Nat.cast_succ]; linarith only [ih]

theorem weight (h : b ∈ Icc (0:ℝ) 1) (hp : p ≤ b) (n k : ℕ) :
    p * tail b n (k-1) + (1-p)*tail b n k ≤ tail b (n+1) k := by
  cases k with
  | zero => simp only [Nat.zero_sub,tail]; linarith
  | succ k =>
    rw [Nat.succ_sub_one,step b n]
    linarith only [mul_le_mul_of_nonneg_left (less h n k) (sub_nonneg.mpr hp)]

def error (a b t : ℝ) (n k : ℕ) :=
  capped ((1-t)*a+t*b) n k - ((1-t)*capped a n k+t*capped b n k)

theorem expand (a b t : ℝ) (n k : ℕ) :
    error a b t (n+1) (k+1) =
      ((1-t)*a+t*b)*error a b t n k +
      (1-((1-t)*a+t*b))*error a b t n (k+1) +
      t*(1-t)*(b-a)*(tail b n (k+1) - tail a n (k+1)) := by
  unfold error
  rw [count _ n k,count a n k,count b n k,← marginal,← marginal]
  ring

theorem chord (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    0 ≤ error a b t n k ∧
    error a b t n k ≤ pairs n * (t*(1-t)*(b-a)^2) * tail b n (k-1) := by
  let p := (1-t)*a+t*b
  let z := t*(1-t)*(b-a)^2
  have u := sub_nonneg.mpr hab
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  have hp : 0 ≤ p := add_nonneg (mul_nonneg ht1 ha.1) (mul_nonneg ht0 hb.1)
  have q : p ≤ b := by unfold p; linarith only [mul_nonneg ht1 u]
  have hp' := sub_nonneg.mpr (q.trans hb.2)
  have hz : 0 ≤ z := by unfold z; positivity
  induction n generalizing k with
  | zero => simp [error,capped,pairs]
  | succ n ih =>
    cases k with
    | zero =>
      have y := (bounds hb (n+1) (0-1)).1
      have he : error a b t (n+1) 0 = 0 := by simp [error,capped]
      rw [he]
      exact ⟨le_rfl,mul_nonneg (mul_nonneg (pairs_nn _) hz) y⟩
    | succ k =>
      obtain ⟨s₁,s₂⟩ := ih k
      obtain ⟨v₁,v₂⟩ := ih (k+1)
      obtain ⟨d₁,d₂⟩ := move hb ha hab n (k+1)
      rw [Nat.succ_sub_one] at v₂ d₂
      rw [expand,Nat.succ_sub_one,pairs]
      have l : 0 ≤ t*(1-t)*(b-a) := by positivity
      refine ⟨add_nonneg (add_nonneg (mul_nonneg hp s₁) (mul_nonneg hp' v₁))
        (mul_nonneg l d₁),?_⟩
      have step := mul_le_mul_of_nonneg_left (weight hb q n k)
        (mul_nonneg (pairs_nn n) hz)
      have grows := mul_le_mul_of_nonneg_left (more hb n k)
        (mul_nonneg (Nat.cast_nonneg n) hz)
      have a₁ := mul_le_mul_of_nonneg_left s₂ hp
      have a₂ := mul_le_mul_of_nonneg_left v₂ hp'
      have a₃ := mul_le_mul_of_nonneg_left d₂ l
      unfold z at step grows
      unfold p at step a₁ a₂
      linear_combination a₁ + a₂ + a₃ + step + grows

theorem monotone (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a ≤ b) (n k : ℕ) : capped a n k ≤ capped b n k := by
  induction k with
  | zero => cases n <;> simp [capped]
  | succ k ih =>
    linarith only [marginal a n k,marginal b n k,(move hb ha hab n (k+1)).1,ih]

theorem compare (h : b ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    tail b n (k+1) ≤ capped b n (k+2) := by
  have u := (bounds h n (k+1)).1
  have z := times_tail h n (k+1)
  rw [Nat.cast_succ] at z
  linarith only [z,marginal b n (k+1),(bounds h n (k+2)).1,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) u]

theorem multi (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    (1 - (n:ℝ)^2/2*(b-a)^2) * capped ((1-t)*a+t*b) n (k+2) ≤
    (1-t)*capped a n (k+2) + t*capped b n (k+2) := by
  obtain ⟨u,v⟩ := chord ha hb hab ht n (k+2)
  rw [Nat.succ_sub_one] at v
  have w : t*tail b n (k+1) ≤ capped ((1-t)*a+t*b) n (k+2) := by
    unfold error at u
    linarith only [u,mul_le_mul_of_nonneg_left (compare hb n k) ht.1,
      mul_nonneg (sub_nonneg.mpr ht.2) (cap_range ha.1 ha.2 n (k+2)).1]
  have z : pairs n * (1-t) ≤ (n:ℝ)^2/2 := by
    linarith only [pairs_eq n,Nat.cast_nonneg (α:=ℝ) n,mul_nonneg (pairs_nn n) ht.1]
  have f := mul_le_mul_of_nonneg_right
    (mul_le_mul z w (mul_nonneg ht.1 (bounds hb n (k+1)).1) (by positivity)) (sq_nonneg (b-a))
  unfold error at v
  linear_combination v + f

end
end Prophet58.Ticket
