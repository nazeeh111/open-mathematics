import MachineSums

/-! The remaining arithmetic operations use bounded sums, branch
and truncating subtraction. Division by zero follows Lean's
convention, with quotient zero and remainder the dividend. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Columns
variable {f g : State → Nat}

theorem const_sum (x n : Nat) : sums (fun _ => x) n = n*x := by
  induction n with
  | zero => simp [sums]
  | succ n ih => rw [sums,ih,Nat.succ_mul]

theorem Realizes.mul (a : Realizes f) (d : Realizes g) : Realizes (fun s => f s * g s) :=
  (a.sum d.up).congr (fun s => by simp only [total,pop_push,const_sum])

theorem Realizes.lt (a : Realizes f) (d : Realizes g) :
    Realizes (fun s => if f s < g s then 1 else 0) := by
  apply ((d.sub a).branch (kon 0) (kon 1)).congr
  intro s
  split <;> split <;> omega

theorem Realizes.eq (a : Realizes f) (d : Realizes g) :
    Realizes (fun s => if f s = g s then 1 else 0) := by
  apply (((a.sub d).add (d.sub a)).branch (kon 1) (kon 0)).congr
  intro s
  split <;> split <;> omega

theorem Realizes.div (a : Realizes f) (d : Realizes g) : Realizes (fun s => f s / g s) := by
  have trial := (((index 0).add (kon 1)).mul d.up).sub a.up
  apply (d.branch (kon 0) (a.sum (trial.branch (kon 1) (kon 0)))).congr
  intro s
  by_cases e : g s = 0
  · simp [e]
  rw [if_neg e]
  simp only [total,pop_push]
  refine (sums_eq _ _ (fun i => flag (i < f s / g s)) ?_).trans ?_
  · intro i _
    change (if (i+1)*g s - f s = 0 then 1 else 0) = flag (i < f s / g s)
    have same : i < f s / g s ↔ (i+1)*g s ≤ f s :=
      Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero e)
    by_cases h : i < f s / g s
    · rw [flag_one.mpr h,if_pos (Nat.sub_eq_zero_of_le (same.mp h))]
    · rw [flag_zero.mpr h,if_neg (fun b => h (same.mpr (Nat.le_of_sub_eq_zero b)))]
  · rw [count_lt,Nat.min_eq_left (Nat.div_le_self _ _)]

theorem Realizes.mod (a : Realizes f) (d : Realizes g) : Realizes (fun s => f s % g s) :=
  (a.sub (d.mul (a.div d))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

theorem Realizes.op (v : Op) (a : Realizes f) (d : Realizes g) :
    Realizes (fun s => v.act (f s) (g s)) := by
  cases v with
  | add => exact a.add d
  | sub => exact a.sub d
  | mul => exact a.mul d
  | div => exact a.div d
  | mod => exact a.mod d
  | eq => exact a.eq d
  | lt => exact a.lt d

theorem simulate (c : Code) : Realizes c.val := by
  induction c with
  | lit n => exact .kon n
  | reg i => exact .index i
  | read k _ _ _ i j l => exact i.query j l k
  | branch _ _ _ i j l => exact i.branch l j
  | op f _ _ i j => exact .op f i j
  | sum _ _ i j => exact i.sum j

end ThreeRows.Bounded.Tableau.TapeMachine
