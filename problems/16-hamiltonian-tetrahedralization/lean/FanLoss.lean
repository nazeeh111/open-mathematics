import Std

/-!
The cut argument and the integer optimization for degree-four insertion.
A trace lists the regions of the cells of a path, without compressing
repeated visits. No bounds on the number of cells in each region are used.
The geometric verification of the two interfaces per side is separate.
-/
namespace FanLoss
set_option maxHeartbeats 1000000

inductive Part where
  | left | right | middle | cap
  deriving DecidableEq, Repr
open Part

def finalPart (s : Part) : List Part → Part
  | [] => s
  | t :: trace => finalPart t trace

def step (z s t : Part) : Nat :=
  if (s = z ∧ t ≠ z) ∨ (s ≠ z ∧ t = z) then 1 else 0

def changes (z s : Part) : List Part → Nat
  | [] => 0
  | t :: trace => step z s t + changes z t trace

/-- An odd number of crossings separates the ends. -/
theorem parity (z s : Part) (trace : List Part) :
    changes z s trace % 2 = step z s (finalPart s trace) := by
  induction trace generalizing s with
  | nil => simp [changes, finalPart, step]
  | cons t rest ih =>
    have h := ih t
    rw [changes, finalPart]
    generalize finalPart t rest = u at h ⊢
    by_cases e : s = z <;> by_cases f : t = z <;> by_cases g : u = z <;>
      simp [step,e,f,g] at h ⊢ <;> omega

theorem positive {z s : Part} {trace : List Part}
    (hs : s ≠ z) (hz : z ∈ trace) : 0 < changes z s trace := by
  induction trace generalizing s with
  | nil => contradiction
  | cons t rest ih =>
    rw [changes]
    by_cases h : t = z
    · simp [step,h,hs] <;> omega
    · have a := ih h ((List.mem_cons.mp hz).resolve_left (Ne.symm h))
      omega

theorem roundTrip {z s : Part} {trace : List Part}
    (hs : s ≠ z) (hz : z ∈ trace) (ht : finalPart s trace ≠ z) :
    2 ≤ changes z s trace := by
  have h := parity z s trace
  simp [step,hs,ht] at h
  have a := positive hs hz
  omega

def separated (s : Part) : List Part → Prop
  | [] => True
  | t :: trace =>
      ¬(s = middle ∧ t = cap) ∧ ¬(s = cap ∧ t = middle) ∧ separated t trace

theorem crossingBound {s : Part} {trace : List Part} (h : separated s trace) :
    changes middle s trace + changes cap s trace ≤
      changes left s trace + changes right s trace := by
  induction trace generalizing s with
  | nil => simp [changes]
  | cons t rest ih =>
    rw [separated] at h
    have a := ih h.2.2
    have k : step middle s t + step cap s t ≤ step left s t + step right s t := by
      cases s <;> cases t <;> simp [step] at h ⊢
    simp only [changes]
    omega

/-- Four regions in cyclic order. Neither middle nor cap can be skipped.
The two boundary interfaces per end region cannot suffice. -/
theorem obstruction (trace : List Part)
    (hr : finalPart left trace = right)
    (hm : middle ∈ trace) (hc : cap ∈ trace)
    (h : separated left trace) (hl : changes left left trace ≤ 2)
    (hu : changes right left trace ≤ 2) : False := by
  have m := roundTrip (s := left) (by decide) hm (by rw [hr]; decide)
  have c := roundTrip (s := left) (by decide) hc (by rw [hr]; decide)
  have a := parity left left trace
  simp [step,hr] at a
  have b := crossingBound h
  omega

/-- With at most one surviving internal fan triangle at most one column
can be retained. A retained column retains its incident triangles. -/
def intact (k i m : Nat) : Prop :=
  (i = 0 ∨ i = k) ∧ (i+1 = m ∨ i+1 = k)

theorem atMostOne {m k i j : Nat} (hm : 3 ≤ m)
    (a : intact k i m) (b : intact k j m) : i = j := by
  unfold intact at *
  omega

def cost (m l r : Nat) := min (m-1) (min (l+1) (r+1))
def flips (m l r : Nat) := min (m-2) (min l r)

theorem upper (m l r : Nat) (hm : 2 ≤ m) :
    cost m l r ≤ (m+l+r+1)/3 ∧ flips m l r ≤ (m+l+r-2)/3 := by
  unfold cost flips
  omega

theorem attainment (s : Nat) (hs : 5 ≤ s) :
    let k := (s+1)/3
    let m := k+1
    let l := k-1
    let r := s-m-l
    3 ≤ m ∧ 1 ≤ l ∧ 1 ≤ r ∧ s = m+l+r ∧
      cost m l r = k ∧ flips m l r = (s-2)/3 := by
  dsimp [cost,flips]
  omega

#print axioms obstruction
#print axioms atMostOne
#print axioms upper
#print axioms attainment
end FanLoss
