import FrameSuite

namespace ThreeRows.Frames
open Transmission Lift Shape

/-- The slot containing the u-th guard. -/
def spot (f : Program) (u : Nat) := u + min f.tests ((u-1)/2)

def oddAt (u : Nat) := u%2 == 1

def reading (f : Program) (w : Stack) : Readings := fun s => sensor f w (spot f s)

def At (f : Program) (i k : Nat) (d : Block) :=
  actual f k i = block (piece d) ∧ style f k = shape (piece d)

def Run (f : Program) (i k : Nat) : List Block → Prop
  | [] => True
  | d :: rest => At f i k d ∧ Run f i (k+1) rest

def two (i j a : Nat) := if a = 0 then i else j
def trio (i j k a : Nat) := if a = 0 then i else if a = 1 then j else k

variable {f : Program} {w : Stack} {s i j k : Nat}

theorem Run.entry {d : List Block} (h : Run f i k d) (u : Nat) (hu : u < d.length) :
    At f i (k+u) d[u]! := by
  induction d generalizing u k with
  | nil => simp at hu
  | cons part t ih =>
    cases u with
    | zero => exact h.1
    | succ u =>
      have h' := ih (k := k+1) h.2 u (by simp at hu; omega)
      rw [show k+u.succ = k+1+u by omega]
      simpa [getElem!_pos,hu,show u < t.length by simp at hu; omega] using h'

theorem spot_first (f : Program) : spot f 0 = 0 := by simp [spot]
theorem spot_second (f : Program) : spot f 1 = 1 := by simp [spot]
theorem spot_end (f : Program) : spot f (f.K+1) = finish f := by
  unfold spot Program.K finish; omega
theorem spot_before (f : Program) : spot f f.K + 1 = finish f := by
  unfold spot Program.K finish; omega
theorem spot_bound (hu : s ≤ f.K+1) : spot f s ≤ finish f := by
  unfold spot Program.K finish at *; omega

theorem guardAt (i : Nat) (hu : s ≤ f.K+1) : At f i (spot f s) (upright (oddAt s)) := by
  have even : s%2 = 0 → style f (spot f s) = up := by
    intro h
    unfold style spot finish Program.K at *
    split <;> try rfl
    split <;> try omega
    split <;> try omega
    split <;> first | rfl | omega
  have odd : s%2 = 1 → style f (spot f s) = down := by
    intro h
    unfold style spot finish Program.K at *
    split <;> try omega
    split <;> try rfl
    split <;> first | rfl | omega
  by_cases b : s%2 = 1
  · unfold At actual
    rw [odd b, show oddAt s = true by simp [oddAt,b]]
    exact ⟨rfl,rfl⟩
  · unfold At actual
    rw [even (by omega), show oddAt s = false by simp [oddAt,b]]
    exact ⟨rfl,rfl⟩

theorem testAt (i : Nat) (hk : k < f.tests) :
    At f i (3*k+3) (f.tile k i).block := by
  have st : style f (3*k+3) = test := by
    unfold style finish
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> first | omega | rfl
  have ix : testNo (3*k+3) = k := by unfold testNo; omega
  unfold At actual
  rw [st]
  simp only [ix]
  cases f.tile k i <;> exact ⟨rfl,rfl⟩

theorem two_sit {b : Frame} {x y : List Block} (letters : b.arms = [x,y])
    (same : x.length = y.length) (hi : i < f.p) (hj : j < f.p) (ne : i ≠ j)
    (bound : k + x.length ≤ finish f + 1)
    (u : Run f i k x) (v : Run f j k y)
    (atEnd : ∀ d, b.join = some d → ∀ r < 3,
       Hinge f (shift k (two i j) (endPoint d (endLow d r) r))
         (shift k (two i j) (endPoint d (endHigh d r) r)) 1) :
    Sits b f k (two i j) := by
  have len : b.span = x.length := by unfold Frame.span; rw [letters]; rfl
  have n : b.arms.length = 2 := by simp [letters]
  refine ⟨?_,?_,?_,?_,?_,atEnd⟩
  · intro a ha; omega
  · intro a ha; unfold two; split <;> assumption
  · intro a ha d hd e
    unfold two at e
    split at e <;> split at e <;> omega
  · intro a ha s hs
    have al : a = 0 ∨ a = 1 := by omega
    rcases al with rfl|rfl
    · unfold Frame.part; rw [letters]; exact (u.entry s (by omega)).1
    · unfold Frame.part; rw [letters]; exact (v.entry s (by omega)).1
  · intro a ha s hs
    have al : a = 0 ∨ a = 1 := by omega
    rcases al with rfl|rfl
    · unfold Frame.part; rw [letters]; exact (u.entry s (by omega)).2
    · unfold Frame.part; rw [letters]; exact (v.entry s (by omega)).2

theorem single_view (tests : Verified) (ok : Valid f w)
    (hu : s ≤ f.K+1) (hi : i < f.p) :
    View uniqueTest [] [single (reading f w s i)] := by
  let d := oddAt s
  have atg := guardAt i hu
  have sit : Sits (solo d) f (spot f s) (fun _ => i) := by
    have len : (solo d).span = 1 := rfl
    have n : (solo d).arms.length = 1 := rfl
    constructor
    · intro l hl; have := spot_bound hu; omega
    · exact fun _ _ => hi
    · intro _ _ _ _ _; omega
    · intro a ha l hl
      have zero : l = 0 := by omega
      have zero' : a = 0 := by omega
      subst l; subst a; exact atg.1
    · intro a ha l hl
      have zero : l = 0 := by omega
      have zero' : a = 0 := by omega
      subst l; subst a; exact atg.2
    · intro _ bad; cases bad
  have v := Frame.shows.view (tests.solo d) sit ok
  have atom := sit.single w (s := 0) (i := 0)
    (show 0 < (solo d).span from Nat.zero_lt_one)
    (show 0 < (solo d).arms.length from Nat.zero_lt_one)
  simpa only [List.map_nil,List.map_cons,atom,Nat.add_zero,reading] using v

theorem three_sit (lo : s ≤ f.K+1) (hi : i < f.p) (hj : j < f.p) (hk : k < f.p)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Sits (three (oddAt s)) f (spot f s) (trio i j k) := by
  have len : (three (oddAt s)).span = 1 := rfl
  have n : (three (oddAt s)).arms.length = 3 := rfl
  constructor
  · intro a ha; have := spot_bound lo; omega
  · intro _ _; unfold trio; split <;> first | assumption | (split <;> assumption)
  · intro _ _ _ _ e; unfold trio at e; repeat' first | split at e | omega
  · intro a ha r hr
    have zero : r = 0 := by omega
    have u : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    subst r
    have := (guardAt (trio i j k a) lo).1
    rcases u with rfl | rfl | rfl <;> exact this
  · intro a ha r hr
    have zero : r = 0 := by omega
    have u : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    subst r
    have := (guardAt (trio i j k a) lo).2
    rcases u with rfl | rfl | rfl <;> exact this
  · intro _ bad; cases bad

theorem triple_view (tests : Verified) (ok : Valid f w)
    (lo : s ≤ f.K+1) (hi : i < f.p) (hj : j < f.p) (hk : k < f.p)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Triple (reading f w s i) (reading f w s j) (reading f w s k) := by
  have sit := three_sit lo hi hj hk ij jk ik
  have applyone := fun u v (cert : threeOK (oddAt s) u v) => Frame.shows.view cert sit ok
  have wx := fun (u v : Nat) (hu : u < 3) (hv : v < 3) =>
    sit.weave w (s := 0) (i := u) (j := v) Nat.zero_lt_one hu hv
  have p := applyone 0 0 (tests.common00 _)
  have q := applyone 0 1 (tests.common01 _)
  have r := applyone 1 1 (tests.common11 _)
  simp only [List.map_cons,List.map_nil,if_true,show (1 : Nat) ≠ 0 by decide,
      if_false,wx 0 1 (by decide) (by decide),wx 1 0 (by decide) (by decide),
      wx 1 2 (by decide) (by decide),wx 2 1 (by decide) (by decide),
      wx 0 2 (by decide) (by decide),wx 2 0 (by decide) (by decide)] at p q r
  exact ⟨p,q,r⟩

end ThreeRows.Frames
