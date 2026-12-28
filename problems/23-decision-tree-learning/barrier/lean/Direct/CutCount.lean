import Direct.CutRun

/-! Rank profiles bound early support size and the number of long paths. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type}

/-- Pascal's recurrence, summing through the mistake budget. -/
def profile : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 1
  | d+1, r+1 => profile d r + profile d (r+1)

theorem profile_pos (d r : ℕ) : 1 ≤ profile d r := by
  induction d generalizing r with
  | zero => simp [profile]
  | succ d ih =>
    cases r with
    | zero => simp [profile]
    | succ r =>
      rw [profile]
      exact (ih r).trans (Nat.le_add_right ..)

theorem prof_weight (d r a : ℕ) (p : 1 ≤ a) :
    a^d * profile d r ≤ a^r * (a+1)^d := by
  induction d generalizing r with
  | zero =>
    simp [profile]
    exact Nat.one_le_pow _ _ p
  | succ d ih =>
    cases r with
    | zero =>
      simp [profile]
      exact Nat.pow_le_pow_left (Nat.le_succ a) _
    | succ r =>
      have l := Nat.mul_le_mul_left a (ih r)
      have h := Nat.mul_le_mul_left a (ih (r+1))
      rw [profile]
      calc
        _ = a * (a^d * profile d r) + a * (a^d * profile d (r+1)) := by ring
        _ ≤ a * (a^r * (a+1)^d) + a * (a^(r+1) * (a+1)^d) :=
          Nat.add_le_add l h
        _ = _ := by ring

theorem survival (d r : ℕ) : 2^d * profile d r ≤ 2^r * 3^d :=
  prof_weight d r 2 (by decide)

theorem support_bound (d r : ℕ) : 8^d * profile d r ≤ 8^r * 9^d :=
  prof_weight d r 8 (by decide)

def prune : ℕ → Budget.Tree I → Budget.Tree I
  | 0, _ => .leaf false
  | _+1, .leaf b => .leaf b
  | d+1, .ask i l r => .ask i (prune d l) (prune d r)

theorem pruned_size (d r : ℕ) (t : Budget.Tree I) (h : t.rank ≤ r) :
    (prune d t).volume ≤ profile d r := by
  induction d generalizing r t with
  | zero => simp [prune,Budget.Tree.volume,profile]
  | succ d ih =>
    cases t with
    | leaf b => exact profile_pos _ _
    | ask i l u =>
      rw [Budget.Tree.rank] at h
      have a := sides l.rank u.rank
      cases r with
      | zero => omega
      | succ r =>
        rw [prune,Budget.Tree.volume,profile]
        rcases a.2.2 with x|x
        · exact Nat.add_le_add (ih r l (by omega)) (ih (r+1) u (by omega))
        · rw [Nat.add_comm]
          exact Nat.add_le_add (ih r u (by omega)) (ih (r+1) l (by omega))

variable [DecidableEq I]

def keys : Budget.Tree I → Finset I
  | .leaf _ => ∅
  | .ask i l r => insert i (keys l ∪ keys r)

theorem uses_keys (t : Budget.Tree I) : t.only (· ∈ keys t) := by
  induction t with
  | leaf => trivial
  | ask i l r left right =>
    rw [keys,Budget.Tree.only]
    exact ⟨mem_insert_self ..,
      l.only_mono left fun j m => mem_insert_of_mem (mem_union_left _ m),
      r.only_mono right fun j m => mem_insert_of_mem (mem_union_right _ m)⟩

theorem keys_volume (t : Budget.Tree I) : (keys t).card < t.volume := by
  induction t with
  | leaf b => simp [keys,Budget.Tree.volume]
  | ask i l r left right =>
    rw [keys,Budget.Tree.volume]
    have a := card_insert_le i (keys l ∪ keys r)
    have b := card_union_le (keys l) (keys r)
    omega

theorem few_names (d r : ℕ) (t : Budget.Tree I) (h : t.rank ≤ r) :
    (keys (prune d t)).card < profile d r :=
  (keys_volume _).trans_le (pruned_size _ _ t h)

end Direct.Cut
