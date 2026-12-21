import Direct.FanPorts
import Direct.FanLedger

/-! Exact accounting on paths of the implemented gate, including early stopping at free vertices. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type}

def allCount (high x : Input I) (ts : List (DT I)) : ℕ :=
  (ts.map (count high x)).sum

theorem at_most_total (high x : Input I) (k : ℕ) (ts : List (DT I)) :
    count high x (sweep k ts) ≤ allCount high x ts := by
  induction ts generalizing k with
  | nil => cases k <;> simp [sweep,count,allCount]
  | cons t ts ih =>
    rw [show allCount high x (t::ts) = count high x t + allCount high x ts from
      by simp [allCount]]
    cases k with
    | zero => simp [sweep,count]
    | succ k =>
      rw [sweep]
      split
      next => simp [count]
      rw [cost_branch]
      exact Nat.add_le_add_left (by split <;> apply ih) _

theorem at_most_one (high x : Input I) (os ts : List (DT I))
    (ok : ∀ t ∈ os, count high x t = fee true (t.run x)) :
    count high x (sweep 1 (os++ts)) ≤ max 1 (allCount high x ts) := by
  induction os with
  | nil => exact (at_most_total _ _ _ _).trans (le_max_right _ _)
  | cons t os ih =>
    rw [List.cons_append,sweep,if_neg (by omega),cost_branch,ok t List.mem_cons_self]
    cases e : t.run x
    · simpa [fee] using ih (fun w u => ok w (List.mem_cons_of_mem t u))
    simp [sweep,count,fee]

theorem charge_front (high x : Input I) (os ts : List (DT I)) (k : ℕ)
    (ok : ∀ t ∈ os, count high x t = fee true (t.run x)) :
    count high x (sweep k (os++ts)) ≤ k + allCount high x ts := by
  induction os generalizing k with
  | nil =>
    rw [List.nil_append]
    exact (at_most_total _ _ _ _).trans (Nat.le_add_left _ _)
  | cons t os ih =>
    cases k with
    | zero => simp [sweep,count]
    | succ k =>
      rw [List.cons_append,sweep]
      split
      next => simp [count]
      rw [cost_branch,ok t List.mem_cons_self]
      have step := fun j => ih j (fun w u => ok w (List.mem_cons_of_mem t u))
      cases e : t.run x
      · simpa [fee] using step (k+1)
      simp only [if_true,fee]
      have := step k
      omega

theorem charge_tail (high x : Input I) (ws ts : List (DT I))
    (ok : ∀ t ∈ ws, count high x t = fee false (t.run x)) :
    allCount high x (ws++ts) ≤ ws.length + allCount high x ts := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.cons_append,List.length_cons,show allCount high x (w::(ws++ts)) =
       count high x w + allCount high x (ws++ts) by simp [allCount],
       ok w List.mem_cons_self]
    have := ih (fun t ht => ok t (List.mem_cons_of_mem w ht))
    unfold fee
    split <;> omega

theorem gate_count (high x : Input I) (os ws ts : List (DT I))
    (ok : ∀ t ∈ os, pureBlock high true t)
    (wa : ∀ t ∈ ws, pureBlock high false t) (q d : ℕ)
    (cap : allCount high x ts ≤ d) :
    count high x (sweep (q+1) ((os++ws)++ts)) ≤ bill q ws.length d := by
  have yes := fun t ht => (block_ok (ok t ht)).2 x
  have no := fun t ht => (block_ok (wa t ht)).2 x
  unfold bill
  rw [List.append_assoc]
  split
  next e =>
    have u : q = 0 := by omega
    have v : ws = [] := List.length_eq_zero_iff.mp (by omega)
    rw [u,v,List.nil_append]
    exact (at_most_one _ _ _ _ yes).trans (max_le_max le_rfl cap)
  have front := charge_front high x os (ws++ts) (q+1) yes
  have back := charge_tail high x ws ts no
  omega

end Direct.Fan
