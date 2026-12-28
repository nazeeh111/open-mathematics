import CyclicCuts
import CompassEvents

namespace Morgan.Comb
open Disk Sweep Arches

def mirrorSlot (v : Strip) (i : Nat) := v.period-1-i

def cell (v : Strip) (t : Nat) : Nat :=
  if t < v.n then t+1 else mirrorSlot v t + 1

def direction (v : Strip) (t : Nat) : Bool :=
  if t < v.n then v.dir t else !v.dir (mirrorSlot v t)

def glyph (outgoing p q h : Bool) :=
  if p = q then if h then 1 else 0 else if (p == h) = outgoing then 2 else 3

def token (v : Strip) (t : Nat) : Nat :=
  if t = 0 ∨ t = v.n then 3 else
    let j := if t < v.n then t else v.period-t
    glyph (decide (t < v.n)) (v.dir (j-1)) (v.dir j) (v.hit (j-1))

def depth (v : Strip) (r : Nat) :=
  total (fun j => riseOf (token v (j+1))) r

def altitude (v : Strip) (t : Nat) : Int :=
  if t < v.n then depth v t else depth v (mirrorSlot v t) - 1

def liftHeight (v : Strip) (k i : Nat) :=
  altitude v i - (if i < k then 2 else 0)

def outSlot (v : Strip) (k i : Nat) := rot v.period k i
def backSlot (v : Strip) (k i : Nat) := rot v.period k (mirrorSlot v i)

def layout (v : Strip) (k : Nat) : Outline where
  n := v.n
  col x := if x < 2 then 0 else cell v (readAt v.period k x)
  pos x := if x < 2 then decide (x = 0) else direction v (readAt v.period k x)
  atom x := if x < 2 then 2 else token v (readAt v.period k (x+1))
  level x := if x < 2 then altitude v k - 2 + x else liftHeight v k (readAt v.period k x)
  u i := if i = 0 then 0 else if v.dir (i-1) then outSlot v k (i-1) else backSlot v k (i-1)
  v i := if i = 0 then 1 else if v.dir (i-1) then backSlot v k (i-1) else outSlot v k (i-1)

structure Anchor (v : Strip) (k : Nat) : Prop where
  pos : 0 < v.n
  index : k < v.period
  reflex : token v k = 3
  starts : direction v k = true

variable {v : Strip} {i j k t : Nat}

theorem whole_size (v : Strip) (k : Nat) : (layout v k).size = v.period+1 := by
  simp only [Outline.size,layout,Strip.period]
  omega

theorem outbound (hi : i < v.n) :
    cell v i = i+1 ∧ direction v i = v.dir i ∧ altitude v i = depth v i :=
  ⟨if_pos hi,if_pos hi,if_pos hi⟩

theorem inbound (hi : i < v.n) :
    cell v (mirrorSlot v i) = i+1 ∧ direction v (mirrorSlot v i) = (!v.dir i) ∧
      altitude v (mirrorSlot v i) = depth v i - 1 := by
  have large : ¬mirrorSlot v i < v.n := by unfold mirrorSlot Strip.period; omega
  have backward : mirrorSlot v (mirrorSlot v i) = i := by unfold mirrorSlot Strip.period; omega
  simp [cell,direction,altitude,large,backward]

theorem flipToken (p q h : Bool) : riseOf (glyph false p q h) = -riseOf (glyph true p q h) := by
  cases p <;> cases q <;> cases h <;> rfl

theorem half_token (lo : 0 < i) (hi : i < v.n) :
    token v i = glyph true (v.dir (i-1)) (v.dir i) (v.hit (i-1)) ∧
    token v (v.period-i) = glyph false (v.dir (i-1)) (v.dir i) (v.hit (i-1)) := by
  have h : v.n < v.period-i := by unfold Strip.period; omega
  have h' : v.period-(v.period-i) = i := by unfold Strip.period; omega
  simp [token,hi,Nat.ne_of_gt lo,Nat.ne_of_lt hi,Nat.ne_of_gt h,
    show v.period-i ≠ 0 by omega,show ¬v.period-i < v.n by omega,h']

theorem turn (n : 0 < v.n) (ht : t < v.period) :
    direction v t = if token v t < 2 then direction v (previous v.period t)
      else !direction v (previous v.period t) := by
  by_cases zero : t = 0
  · subst t
    rw [show previous v.period 0 = mirrorSlot v 0 by simp [previous,mirrorSlot],
      (inbound n).2.1,(outbound n).2.1]
    simp [token]
  rw [previous,if_neg zero]
  have tot : v.period = v.n + v.n := rfl
  by_cases far : t = v.n
  · subst t
    have red : mirrorSlot v v.n = v.n-1 := by unfold mirrorSlot; omega
    rw [direction,if_neg (by omega),red,(outbound (v := v) (i := v.n-1) (by omega)).2.1]
    simp [token]
  by_cases e : t < v.n
  · rw [(half_token (Nat.pos_of_ne_zero zero) e).1,(outbound e).2.1,
      (outbound (v := v) (i := t-1) (by omega)).2.1]
    cases v.dir (t-1) <;> cases v.dir t <;> cases v.hit (t-1) <;> rfl
  let x := v.period - t
  have l : 0 < x := by unfold x; omega
  have h : x < v.n := by unfold x; omega
  have pre : t-1 = mirrorSlot v x := by unfold mirrorSlot x; omega
  have post : t = mirrorSlot v (x-1) := by unfold mirrorSlot x; omega
  have ta := (half_token l h).2
  rw [show v.period-x = t by unfold x; omega] at ta
  rw [ta,pre,(inbound h).2.1,post,(inbound (v := v) (i := x-1) (by omega)).2.1]
  cases v.dir (x-1) <;> cases v.dir x <;> cases v.hit (x-1) <;> rfl

theorem depth_step (lo : 0 < t) (hi : t < v.period) :
    altitude v t = altitude v (t-1) + riseOf (token v t) := by
  have tot : v.period = v.n + v.n := rfl
  by_cases eq : t = v.n
  · subst t
    have red : mirrorSlot v v.n = v.n-1 := by unfold mirrorSlot; omega
    rw [altitude,if_neg (by omega),red,(outbound (v := v) (i := v.n-1) (by omega)).2.2]
    simp [token,riseOf]; omega
  by_cases e : t < v.n
  · rw [(outbound e).2.2,(outbound (v := v) (i := t-1) (by omega)).2.2]
    cases t with
    | zero => contradiction
    | succ i => rfl
  let x := v.period - t
  have l : 0 < x := by unfold x; omega
  have h : x < v.n := by unfold x; omega
  have pre : t-1 = mirrorSlot v x := by unfold mirrorSlot x; omega
  have post : t = mirrorSlot v (x-1) := by unfold mirrorSlot x; omega
  have ta := (half_token l h).2
  rw [show v.period-x = t by unfold x; omega] at ta
  have car : depth v x = depth v (x-1) + riseOf (token v x) := by
    rw [← Nat.sub_add_cancel l]
    rfl
  rw [ta,flipToken,← (half_token l h).1,pre,(inbound h).2.2,post,
    (inbound (v := v) (i := x-1) (by omega)).2.2]
  omega

theorem rotated_step (hk : k < v.period) (l : 2 ≤ i) (r : i < v.period+1) :
    liftHeight v k (readAt v.period k (i+1)) =
      liftHeight v k (readAt v.period k i) + riseOf (token v (readAt v.period k (i+1))) := by
  let t := readAt v.period k (i+1)
  let u := readAt v.period k i
  have ht := at_bounds hk (z := i+1) (by omega) r
  change t < _ at ht
  have eq : previous v.period t = u := prev_at hk l r
  change liftHeight v k t = liftHeight v k u + riseOf (token v t)
  by_cases z : t = 0
  · have f : u = mirrorSlot v 0 := by rw [z] at eq; simpa [previous,mirrorSlot] using eq.symm
    have n : 0 < v.n := by unfold Strip.period at hk; omega
    have nz : 0 < k := by unfold t readAt at z; split at z <;> omega
    have j : ¬u < k := by unfold mirrorSlot at f; omega
    unfold liftHeight
    rw [if_neg j,z,if_pos nz,f,(inbound n).2.2,(outbound n).2.2]
    simp [token,riseOf]; omega
  have l1 : u = t-1 := by simpa [previous,z] using eq.symm
  have z1 : t ≠ k := by unfold t readAt; split <;> omega
  have z2 : (t < k) = (u < k) := propext (by omega)
  have h := depth_step (v := v) (t := t) (by omega) ht
  rw [← l1] at h
  unfold liftHeight
  by_cases n : t < k
  · rw [if_pos n,if_pos (z2 ▸ n)]; omega
  rw [if_neg n,if_neg (by omega)]
  omega

end Morgan.Comb
