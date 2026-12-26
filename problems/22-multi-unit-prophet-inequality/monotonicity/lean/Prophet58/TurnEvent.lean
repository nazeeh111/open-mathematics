import Prophet58.TurnWalk
import Prophet58.RankTrace

/-! With two selections, keeping both slots through the last rejection
is an increasing event under deletion of any rejection. -/
namespace Prophet58.Turn
noncomputable section
open Rank

def waits : ℕ → Bits → ℝ
  | 0, _ => 1
  | _+1, [] => 0
  | _+1, true:: _ => 0
  | b+1, false::l => waits b l

theorem between (b : ℕ) (l : Bits) : 0 ≤ waits b l ∧ waits b l ≤ 1 := by
  induction b generalizing l with
  | zero => simp [waits]
  | succ b ih =>
    cases l with
    | nil => simp [waits]
    | cons a l =>
      cases a
      · exact ih l
      · simp [waits]

theorem persists {i b : ℕ} (l : Bits) (hi : i < b) :
    waits b l ≤ waits (b-1) (Rank.erase i b l) := by
  induction b generalizing l with
  | zero => omega
  | succ b ih =>
    cases l with
    | nil => rw [waits]; exact (between _ _).1
    | cons a l =>
      cases a
      · rw [waits,Rank.erase,Nat.add_sub_cancel]
        split
        · exact le_rfl
        cases b with
        | zero => omega
        | succ b => exact ih l (by omega)
      · rw [waits]; exact (between _ _).1

theorem small {j b : ℕ} {t : Tree} (h : Fits j b t) (hj : j ≤ 1) : late t = 0 := by
  induction h with
  | full => rfl
  | forced j =>
    have : j = 0 := by omega
    subst j
    norm_num [late]
  | step p _ _ _ _ h1 h2 =>
    rw [late,h1 (by omega),h2 hj]
    simp [mix]

theorem late_avg {b : ℕ} {t : Tree} (h : Fits 2 b t) :
    late t = avg t (waits b) := by
  induction b generalizing t with
  | zero =>
    cases h
    norm_num [late,avg,waits]
  | succ b ih =>
    cases h with
    | step p _ _ l r =>
      rw [late,small l le_rfl,ih r,avg]
      change mix p 0 _ = mix p (avg _ (fun _ => 0)) _
      rw [avg_const]
      rfl

theorem monotone {b : ℕ} {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (w : Fin n → Bits) (r : Fin n → ℕ) (hr : ∀ i, r i < b) :
    ∑ i, p i * waits b (w i) ≤ ∑ i, p i * waits (b-1) (Rank.erase (r i) b (w i)) :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (persists _ (hr i)) (hp i)

end
end Prophet58.Turn
