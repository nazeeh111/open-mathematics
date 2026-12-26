import HiddenAngle

/-! Splitting at a straight step is possible when the transit charges
from the other side vanish in both directions. This criterion is
independent of which columns are maximal in the rank order. -/
namespace Morgan.Bank.Road
open Sweep DiskWords

structure ClearCut (r : Road) (k : Nat) : Prop where
  left : ∀ i, i<k → r.straight i → total (r.signal i) k = total (r.signal i) r.len
  right : ∀ i, k≤i → i<r.len → r.straight i → total (r.signal i) k=0

variable {r : Road} {i j k : Nat}

theorem ClearCut.front (e : r.ClearCut k) (u : k ≤ r.len) (a : r.Active) :
    (r.front k).Active := by
  intro i l p
  have q : i < k := l
  have w := (a i (by omega) p)
  have t : (r.front k).level i=r.level i := by rw [level,front_letters];rfl
  rw [t]
  exact ⟨w.1,(e.left i q p).trans w.2⟩

theorem rest_signal (r : Road) (k i j : Nat) :
    (r.rest k).signal i j=r.signal (k+i) (k+j) := by
  unfold signal
  have f : (i%2=j%2) ↔ ((k+i)%2=(k+j)%2) := by omega
  by_cases h : i%2=j%2
  · rw [if_pos h,if_pos (f.mp h)]
    rfl
  rw [if_neg h,if_neg (mt f.mpr h)]

theorem total_rest (r : Road) (k i j : Nat) :
    total (r.signal (k+i)) (k+j) =
      total (r.signal (k+i)) k + total ((r.rest k).signal i) j := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [← Nat.add_assoc,total_step,ih,total_step _ j,rest_signal,Int.add_assoc]

theorem rest_level (r : Road) (k i : Nat) :
    r.level (k+i) = r.level k + turn ((r.rest k).letters 0 i) := by
  rw [level,level,letters_split,turn_app,Nat.zero_add,rest_letters,Nat.add_zero,Int.add_assoc]

theorem ClearCut.at_base (e : r.ClearCut k) (l : k < r.len) (p : r.straight k)
    (a : r.Active) : r.level k = r.base k := by
  rw [(a _ l p).1,e.right k (Nat.le_refl _) l p,Int.mul_zero,Int.mul_zero,Int.sub_zero]

theorem ClearCut.rest (e : r.ClearCut k) (u : k ≤ r.len) (a : r.Active)
    (h : r.level k = r.base k) : (r.rest k).Active := by
  intro i l p
  change i<r.len-k at l
  have q : k+i < r.len := by omega
  have t : r.straight (k+i) := p
  have w := a (k+i) q t
  have b := e.right (k+i) (by omega) q t
  have f : (r.rest k).level i = r.level (k+i) := by
    rw [rest_level,h];rfl
  have z := total_rest r k i (r.len-k)
  rw [Nat.add_sub_of_le u,b,Int.zero_add] at z
  have m := total_rest r k i i
  rw [b,Int.zero_add] at m
  rw [f]
  rw [z,m] at w
  exact w

theorem ClearCut.assemble (e : r.ClearCut k) (l : k<r.len) (p : r.straight k) (a : r.Active)
    (x : (r.front k).Paper) (y : (r.rest k).Paper) : r.Paper := by
  apply Paper.join x y (splice (Nat.le_of_lt l)) rfl
  unfold word
  rw [front_letters]
  exact e.at_base l p a

end Morgan.Bank.Road
