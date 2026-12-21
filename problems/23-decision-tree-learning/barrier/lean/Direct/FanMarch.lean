import Direct.FanGraft
import Direct.FanPivots

/-! The short-circuit threshold computation and its polynomial. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type}

/-- Short circuit as soon as the answer is forced in either direction. -/
def sweep : ℕ → List (DT I) → DT I
  | 0, _ => .leaf true
  | _+1, [] => .leaf false
  | k+1, t::ts => if ts.length < k then .leaf false
    else branch (sweep (k+1) ts) (sweep k ts) t

theorem impossible {k : ℕ} {xs : List ℂ} (h : xs.length < k) : pass k xs = 0 := by
  induction xs generalizing k with
  | nil => cases k with
    | zero => omega
    | succ k => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [pass_cons,ih (k := k) (by omega),ih (k := k-1) (by omega)]
    ring

theorem sweep_poly (x : Point I) (k : ℕ) (ts : List (DT I)) :
    interp x (sweep k ts) = pass k (ts.map (interp x)) := by
  induction ts generalizing k with
  | nil => cases k <;> rfl
  | cons t ts ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [sweep]
      split
      next lt =>
        rw [impossible (by simp only [List.length_map,List.length_cons];omega)]
        rfl
      next =>
        rw [interp_branch,ih,ih,List.map_cons,pass_cons,Nat.succ_sub_one]

theorem pass_perm {xs ys : List ℂ} (p : xs.Perm ys) (k : ℕ) : pass k xs = pass k ys := by
  induction p generalizing k with
  | nil => rfl
  | cons x _ ih =>
    rw [pass_cons,pass_cons,ih,ih]
  | swap a b zs =>
    rw [pass_cons k b,pass_cons k a zs,pass_cons (k-1) a zs,
      pass_cons k a,pass_cons k b zs,pass_cons (k-1) b zs]
    ring
  | trans _ _ l r => exact (l k).trans (r k)

variable [DecidableEq I]

def splitUp (ts : List (DT I)) :=
  ts.Pairwise (fun l r => Disjoint (area l) (area r))

theorem sweep_uses {ts : List (DT I)} {k : ℕ} {i : I}
    (h : i ∈ area (sweep k ts)) : ∃ t ∈ ts, i ∈ area t := by
  induction ts generalizing k with
  | nil => cases k <;> simp [area,sweep] at h
  | cons t ts ih =>
    cases k with
    | zero => simp [sweep,area] at h
    | succ k =>
      rw [sweep] at h
      split at h
      next => simp [area] at h
      have e := branch_area _ _ _ h
      simp only [mem_union] at e
      rcases e with (head|left)|right
      · exact ⟨t,List.mem_cons_self,head⟩
      · obtain ⟨a,u,v⟩ := ih left
        exact ⟨a,List.mem_cons_of_mem t u,v⟩
      obtain ⟨a,u,v⟩ := ih right
      exact ⟨a,List.mem_cons_of_mem t u,v⟩

theorem sweep_fresh (ts : List (DT I)) (k : ℕ) (part : splitUp ts)
    (h : ∀ t ∈ ts, fresh t) : fresh (sweep k ts) := by
  induction ts generalizing k with
  | nil => cases k <;> simp [sweep,fresh]
  | cons t ts ih =>
    cases k with
    | zero => simp [sweep,fresh]
    | succ k =>
      rw [sweep]
      split
      next => exact trivial
      obtain ⟨p,r⟩ := List.pairwise_cons.mp part
      have now (j : ℕ) := ih j r (fun a ha => h a (List.mem_cons_of_mem t ha))
      have sep (j : ℕ) : Disjoint (area t) (area (sweep j ts)) := by
        rw [Finset.disjoint_left]
        intro i hi inside
        obtain ⟨a,ha,inA⟩ := sweep_uses inside
        exact Finset.disjoint_left.mp (p a ha) hi inA
      exact fresh_branch (h t List.mem_cons_self) (now _) (now _) (sep _) (sep _)

end Direct.Fan
