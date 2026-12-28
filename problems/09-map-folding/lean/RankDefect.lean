import ClaspRule

/-! The uncovered initial column in a partial pairing gives a
boundary term. Keeping it explicitly gives a turning formula for
paths whose initial column may itself be covered. -/
namespace Morgan.Bank
open Sweep

variable {b : Board} {n i : Nat}

theorem balance_tip {f g : Nat → Int}
    (pairs : ∀ k, k+1 < n → k%2 = n%2 → f k + f (k+1) = g k + g (k+1)) :
    total f n = total g n + (if n%2=0 then 0 else f 0-g 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [total]
    | 1 => simp [total]; omega
    | i+2 =>
      have t := ih i (by omega) (fun k a p => pairs k (by omega) (by omega))
      rw [total_step,total_step,total_step,total_step,t,
        show (i+2)%2=i%2 by omega]
      have := pairs i (by omega) (by omega)
      omega

theorem Board.Legal.move_load (e : b.Legal) (hi : i+1 < b.s.n) :
    b.load (i+1) = b.load i +
      (if i%2=0 then 0 else b.charges (i+1) 0-b.charges i 0) + b.charges (i+1) i := by
  unfold Board.load
  rw [total_step]
  apply congrArg (· + b.charges (i+1) i)
  apply balance_tip
  intro k hk eq
  have r := e.across _ _ hk hi eq
  unfold charges
  rw [e.reverse _ (by omega)]
  rw [Int.neg_mul,Int.neg_mul,← Int.sub_eq_add_neg,← Int.sub_eq_add_neg,
    ← Int.mul_sub,← Int.mul_sub]
  congr 1
  omega

theorem Board.Legal.stripped (e : b.Legal) (l : i<b.s.n) :
    b.load i = total (b.crossings i) i + (if i%2=0 then 0 else b.charges i 0) := by
  suffices ∀ n, n ≤ i → n%2=i%2 → total (b.charges i) n =
      total (b.crossings i) n + (if n%2=0 then 0 else b.charges i 0) from
    this i (Nat.le_refl _) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h p
    match n with
    | 0 => simp [total]
    | 1 =>
      simp [total,crossings,show 0%2 ≠ i%2 by omega]
    | k+2 =>
      have t := ih k (by omega) (by omega) (by omega)
      rw [total_step,total_step,total_step,total_step,t,show (k+2)%2=k%2 by omega]
      have q : k%2=i%2 := by omega
      have z : (k+1)%2 ≠ i%2 := by omega
      simp only [crossings,q,if_true,if_neg z,charges,jump,e.reverse k (by omega),
        Int.mul_sub,Int.neg_mul]
      omega

theorem Board.Legal.color (e : b.Legal) (l : i<b.s.n) :
    b.side i = if i%2=0 then b.side 0 else -b.side 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [e.reverse i l,ih (by omega)]
    split <;> split <;> omega

theorem Board.Legal.move_stripped (e : b.Legal) (l : i+1 < b.s.n) :
    total (b.crossings (i+1)) (i+1) =
      total (b.crossings i) i + b.charges (i+1) i +
        b.side (i+1) * b.probe (i+1) 0 := by
  have w := e.move_load l
  rw [e.stripped l,e.stripped (by omega)] at w
  rw [e.color l]
  unfold charges at *
  by_cases h : i%2=0
  · simp only [h,if_true,if_neg (show (i+1)%2≠0 by omega),Int.neg_mul] at w ⊢
    omega
  simp only [if_neg h,if_pos (show (i+1)%2=0 by omega)] at w ⊢
  omega

end Morgan.Bank
