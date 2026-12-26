import DiskClock

/-! Insert an exterior pair of corners immediately before position k.
The old slots are then numbered 2 through m+1. -/
namespace Morgan.Comb
open Arches

def rot (m k x : Nat) := if x < k then m+x-k+2 else x-k+2
def readAt (m k z : Nat) := if k+z-2 < m then k+z-2 else k+z-2-m
def previous (m j : Nat) := if j = 0 then m-1 else j-1
def next (m j : Nat) := if j+1 < m then j+1 else 0

variable {m k i j u v x z : Nat}

theorem rot_bounds (hk : k < m) (hi : i < m) :
    2 ≤ rot m k i ∧ rot m k i ≤ m+1 := by unfold rot; split <;> omega

@[simp] theorem rot_self (m k : Nat) : rot m k k = 2 := by simp [rot]

theorem at_bounds (hk : k < m) (_l : 2 ≤ z) (u : z ≤ m+1) :
    readAt m k z < m := by unfold readAt; split <;> omega

theorem inverse_r (hk : k < m) (hi : i < m) :
    readAt m k (rot m k i) = i := by unfold readAt rot; (repeat' split) <;> omega

theorem inverse_l (hk : k < m) (l : 2 ≤ z) (u : z ≤ m+1) :
    rot m k (readAt m k z) = z := by unfold rot readAt; (repeat' split) <;> omega

theorem at_mod (hk : k < m) (_l : 2 ≤ z) (u : z ≤ m+1) :
    readAt m k z = (k+z-2)%m := by
  unfold readAt
  split
  next h => exact (Nat.mod_eq_of_lt h).symm
  next h =>
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem prev_at (hk : k < m) (l : 2 ≤ z) (u : z < m+1) :
    previous m (readAt m k (z+1)) = readAt m k z := by
  unfold previous readAt; (repeat' split) <;> omega

theorem last_before (hk : k < m) : readAt m k (m+1) = previous m k := by
  unfold previous readAt; (repeat' split) <;> omega

theorem rot_ne (hk : k < m) (_hi : i < m) (ne : i ≠ k) : 2 < rot m k i := by
  unfold rot; split <;> omega

def enclosed (m k i j z : Nat) :=
  min (rot m k i) (rot m k j) ≤ rot m k z ∧
    rot m k z < max (rot m k i) (rot m k j)

private theorem inner (hi : i ≤ j) (hj : j < m) (hz : z < m) (hk : k < m) :
    enclosed m k i j z ↔
      ((i ≤ z ∧ z < j) ↔ ¬(i < k ∧ k ≤ j)) := by
  unfold enclosed rot
  (repeat' split) <;> omega

theorem symmetric_half (n : Nat) (hk : k < n+n) (p : 0 < i) (hi : i < n) (hu : u < n) :
    enclosed (n+n) k i (n+n-i) u ↔ enclosed (n+n) k i (n+n-i) (n+n-1-u) := by
  rw [inner (by omega) (by omega) (by omega) hk,inner (by omega) (by omega) (by omega) hk]
  omega

private theorem strictly_inner (hi : i < j) (hj : j < m) (hz : z < m) (hk : k < m)
    (a : z ≠ i) (b : z ≠ j) :
    inside (rot m k i) (rot m k j) (rot m k z) ↔
      ((i ≤ z ∧ z < j) ↔ ¬(i < k ∧ k ≤ j)) := by
  rw [← inner (Nat.le_of_lt hi) hj hz hk]
  have l : rot m k i ≠ rot m k z := by
    intro e
    have eq := congrArg (readAt m k) e
    rw [inverse_r hk (by omega),inverse_r hk hz] at eq
    omega
  have r : rot m k j ≠ rot m k z := by
    intro e
    have eq := congrArg (readAt m k) e
    rw [inverse_r hk hj,inverse_r hk hz] at eq
    omega
  unfold inside enclosed
  omega

theorem outside_pair (n : Nat) (hk : k < n+n) (hi : i < n) (hu : u < n) (ne : i ≠ u) :
    Apart (rot (n+n) k i) (rot (n+n) k (n+n-1-i))
          (rot (n+n) k u) (rot (n+n) k (n+n-1-u)) := by
  unfold Apart
  rw [strictly_inner (by omega) (by omega) (by omega) hk (by omega) (by omega),
      strictly_inner (by omega) (by omega) (by omega) hk (by omega) (by omega)]
  omega

theorem reflected_event (n : Nat) (hk : k < n+n) (p : 0 < i) (hi : i < n) (hu : u < n) :
    let a := rot (n+n) k i
    let b := rot (n+n) k (n+n-i)
    let x := rot (n+n) k u
    let y := rot (n+n) k (n+n-1-u)
    (min a b ≤ x ∧ x < max a b ↔ min a b ≤ y ∧ y < max a b) :=
  symmetric_half n hk p hi hu

end Morgan.Comb
