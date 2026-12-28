import ArmTurns
import Recut

namespace Morgan.Bank
open Comb DiskWords

variable {v : Strip} {i j k t : Nat}

private theorem jump (hi : i < v.period) (e : Comb.next v.period i = j) :
    Ride v i [token v j] j := by
  subst j
  exact .more hi rfl (.halt (by unfold Comb.next; split <;> omega))

theorem runRight (h : k+i+j+1=v.n) :
    Ride v (k+i) (toRight v k i j) (mirrorSlot v (k+i)) := by
  have n : v.period=v.n+v.n := rfl
  induction j generalizing i with
  | zero =>
    rw [toRight_zero,show mirrorSlot v (k+i) = v.n by unfold mirrorSlot; omega]
    have a : token v v.n = 3 := by simp [token]
    rw [← a]
    exact jump (by omega) (by unfold Comb.next; split <;> omega)
  | succ j ih =>
    rw [toRight_step (by omega)]
    have b : Comb.next v.period (k+i) = k+i+1 := by unfold Comb.next; split <;> omega
    apply Ride.more (by omega) (by rw [b])
    rw [b,Nat.add_assoc k i 1]
    have c : Comb.next v.period (mirrorSlot v (k+(i+1))) = mirrorSlot v (k+i) := by
      unfold Comb.next mirrorSlot; split <;> omega
    have q := jump (v:=v) (by unfold mirrorSlot; omega) c
    rw [show mirrorSlot v (k+i) = v.period-(k+(i+1)) by unfold mirrorSlot; omega] at q ⊢
    exact (ih (i:=i+1) (by omega)).app q

theorem runLeft (b : k < v.n) (h : i+j=k) :
    Ride v (mirrorSlot v (k-i)) (toLeft v k i j) (k-i) := by
  have n : v.period=v.n+v.n := rfl
  induction j generalizing i with
  | zero =>
    rw [toLeft_zero,show k-i=0 by omega]
    have a : token v 0 = 3 := by simp [token]
    rw [← a]
    exact jump (by unfold mirrorSlot; omega) (by unfold Comb.next mirrorSlot; split <;> omega)
  | succ j ih =>
    rw [toLeft_step b (by omega)]
    have l : i<k := by omega
    have a : Comb.next v.period (mirrorSlot v (k-i)) = v.period-(k-i) := by
      unfold Comb.next mirrorSlot; split <;> omega
    apply Ride.more (by unfold mirrorSlot; omega) (by rw [a])
    rw [a,show v.period-(k-i) = mirrorSlot v (k-(i+1)) by unfold mirrorSlot; omega]
    exact (ih (i:=i+1) (by omega)).app (jump (by omega) (by unfold Comb.next; split <;> omega))

theorem together (h : k < v.n) (r : Arm (segment (right v k))) (l : Arm (segment (left v k))) :
    CutSuccess v := by
  have m : v.period = v.n+v.n := rfl
  have p : Ride v k (orient (v.dir k) (segment (right v k))) (mirrorSlot v k) :=
    runRight (v:=v) (k:=k) (i:=0) (j:=(right v k).n-1) (by simp [right]; omega)
  have q : Ride v (mirrorSlot v k) (orient (!v.dir k) (segment (left v k))) k :=
    runLeft (i:=0) (j:=(left v k).n-1) h (by simp [left])
  cases e : v.dir k
  · simp only [e,orient,Bool.false_eq_true,if_false,Bool.not_false,if_true] at p q
    apply recut (p.app q) _ ((outbound h).2.1.trans e) (r.combine l)
    simp only [List.length_append,List.length_reverse,segment,journey_len,left,right]
    omega
  simp only [e,orient,Bool.false_eq_true,if_false,Bool.not_true,if_true] at p q
  apply recut (q.app p) _ (by rw [(inbound h).2.1,e];rfl) (l.combine r)
  simp only [List.length_append,List.length_reverse,segment,journey_len,left,right]
  omega

end Morgan.Bank
