import Direct.FanFill
import Direct.FanSums

/-! Cost and image of short-circuit signed conjunctions and disjunctions. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type}

/-- b = true gives an OR of signed literals. b = false gives an AND.
The sign of each literal is fixed by its prescribed charged answer. -/
def side (high : Input I) (b : Bool) (l : List I) :=
  sweep (if b then 1 else l.length) (l.map (raw high b))

theorem too_many {ts : List (DT I)} {k : ℕ} (h : ts.length < k) :
    sweep k ts = .leaf false := by
  cases k with
  | zero => omega
  | succ k =>
    cases ts with
    | nil => rfl
    | cons t ts => rw [sweep,if_pos (Nat.lt_of_succ_lt_succ h)]

theorem one_charge (high x : Input I) (b : Bool) (l : List I) :
    count high x (side high b l) = fee b ((side high b l).run x) := by
  unfold side
  induction l with
  | nil => cases b <;> rfl
  | cons i is ih =>
    rw [List.map_cons]
    cases b with
    | true =>
      simp only [if_true] at ih ⊢
      rw [sweep,if_neg (by omega),cost_branch,apply_branch,raw_count]
      cases e : (raw high true i).run x
      · simpa only [Bool.false_eq_true,if_false,fee,Nat.zero_add,reduceCtorEq] using ih
      simp [fee,sweep,count,UniformBarrier.Tree.run]
    | false =>
      simp only [Bool.false_eq_true,if_false,List.length_cons] at ih ⊢
      rw [sweep,if_neg (by simp),too_many (by simp),cost_branch,apply_branch,raw_count]
      cases e : (raw high false i).run x
      · simp [fee,count,UniformBarrier.Tree.run]
      simpa only [if_true,fee,Nat.zero_add,reduceCtorEq,if_false] using ih

variable [DecidableEq I]

theorem side_fresh (high : Input I) (b : Bool) {l : List I} (h : l.Nodup) :
    fresh (side high b l) := raw_sweep high b _ h

omit [DecidableEq I] in
theorem plain_pair (high : Input I) (b : Bool) (l : List I) (xs : List ℂ)
    (len : l.length = xs.length) (h : ∀ z ∈ xs, safe z) :
    List.Forall₂ hits (l.map (raw high b)) xs := by
  induction l generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons x xs => simp at len
  | cons i l ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      exact .cons (raw_hits high b i (h x List.mem_cons_self))
        (ih xs (Nat.succ.inj len) (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem side_image (high : Input I) (b : Bool) {l : List I}
    (one : 1 ≤ l.length) (nodup : l.Nodup) {x : ℂ} (h : safe x) :
    hits (side high b l) x := by
  obtain ⟨n,len⟩ := Nat.exists_eq_succ_of_ne_zero (show l.length ≠ 0 by omega)
  let p : ℂ := if b then 0 else 1
  let word := List.replicate n p ++ [x]
  have good : List.Forall₂ hits (l.map (raw high b)) word := by
    apply plain_pair
    · simp [word,len,add_comm]
    intro y hy
    rcases List.mem_append.mp hy with l0|l1
    · rw [(List.mem_replicate.mp l0).2]
      cases b
      · exact safe_one
      exact safe_zero
    rw [List.mem_singleton.mp l1]
    exact h
  have e : pass (if b then 1 else l.length) word = x := by
    have id1 : pass 1 [x] = x := by simp [pass]
    cases b
    · change gap 0 l.length (List.replicate n 1 ++ [x]) = x
      rw [show l.length = 1+n by omega,add_ones]
      exact id1
    change gap 0 1 (List.replicate n 0 ++ [x]) = x
    rw [add_zeroes]
    exact id1
  simpa only [side,e] using sweep_image (if b then 1 else l.length) (raw_split _ _ nodup) good

theorem square_image (high : Input I) {l : List I}
    (two : 2 ≤ l.length) (nodup : l.Nodup) {x : ℂ} (h : safe x) :
    hits (side high false l) (x^2) := by
  let n := l.length-2
  let word := List.replicate n (1:ℂ) ++ [x,x]
  have good : List.Forall₂ hits (l.map (raw high false)) word := by
    apply plain_pair
    · simp only [word,n,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      omega
    intro y hy
    rcases List.mem_append.mp hy with l0|l1
    · rw [(List.mem_replicate.mp l0).2]
      exact safe_one
    have u : y = x := by simpa using l1
    rwa [u]
  have e : pass l.length word = x^2 := by
    change gap 0 l.length (List.replicate n 1 ++ [x,x]) = _
    rw [show l.length = 2+n by dsimp [n];omega,add_ones]
    simp [gap,pass,sq]
  simpa only [side,Bool.false_eq_true,if_false,e] using
    sweep_image l.length (raw_split _ _ nodup) good

end Direct.Fan
