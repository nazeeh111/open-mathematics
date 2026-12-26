import ArcChanges

/-! Read a boundary by listing its straight-through markers with their
integer turning levels. Height zero has positive direction. -/
namespace Morgan.DiskWords
open Sweep

structure Pulse where
  h : Int
  mark : Nat
  deriving DecidableEq, Repr

def pos (h : Int) := decide (h%2 = 0)

inductive Bent : Int → Word → Int → Prop where
  | nil {h} : Bent h [] h
  | up {h k w} : Bent (h+1) w k → Bent h (2::w) k
  | down {h k w} : Bent (h-1) w k → Bent h (3::w) k

inductive Track : Int → Word → Int → List Pulse → Prop where
  | turns {i w j} : Bent i w j → Track i w j []
  | step {i u h a v j ys} (r : Bent i u h) (m : a < 2) (tail : Track h v j ys) :
      Track i (u++a::v) j (⟨h,a⟩::ys)

variable {h i j k : Int} {x y z w : Word} {ms ns : List Pulse} {p : Bool} {a : Nat}

theorem pos_inc (i : Int) : pos (i+1) = !pos i := by
  unfold pos
  by_cases h : i%2 = 0
  · simp [h,show (i+1)%2 ≠ 0 by omega]
  simp [h,show (i+1)%2 = 0 by omega]

theorem pos_dec (i : Int) : pos (i-1) = !pos i := by
  rw [show i-1 = (i-2)+1 by omega,pos_inc]
  unfold pos; rw [show (i-2)%2 = i%2 by omega]

theorem Bent.run_eq (t : Bent i x j) : run (pos i) x = pos j := by
  induction t with
  | nil => rfl
  | up _ ih => rw [run_cons,← ih,pos_inc]; rfl
  | down _ ih => rw [run_cons,← ih,pos_dec]; rfl

theorem Track.run_eq (t : Track i x j ms) : run (pos i) x = pos j := by
  induction t with
  | turns a => exact a.run_eq
  | step a b _ ih => simp [a.run_eq,Morgan.DiskWords.step,b,ih]

theorem Bent.app (t : Bent i x j) (u : Bent j y k) : Bent i (x++y) k := by
  induction t with
  | nil => exact u
  | up _ ih => exact .up (ih u)
  | down _ ih => exact .down (ih u)

theorem Track.pre (t : Bent i x j) (u : Track j y k ms) : Track i (x++y) k ms := by
  cases u with
  | turns a => exact .turns (t.app a)
  | step a b r => rw [← List.append_assoc]; exact .step (t.app a) b r

theorem Track.app (t : Track i x j ms) (u : Track j y k ns) : Track i (x++y) k (ms++ns) := by
  induction t with
  | turns a => exact .pre a u
  | step a b _ ih => rw [List.append_assoc,List.cons_append]; exact .step a b (ih u)

def route (d : Int) : Word := List.replicate d.toNat 2 ++ List.replicate (-d).toNat 3

theorem add_route (p : Bool) (d : Int) : SamePath p (2::route d) (route (d+1)) := by
  unfold route
  by_cases h : 0 ≤ d
  · rw [show (d+1).toNat=d.toNat+1 by omega,show (-d).toNat=0 by omega,
      show (-(d+1)).toNat=0 by omega,List.replicate_succ]
    exact .rfl _ _
  rw [show d.toNat=0 by omega,show (d+1).toNat=0 by omega,
    show (-d).toNat=(-(d+1)).toNat+1 by omega,List.replicate_succ]
  exact .cr _ _

theorem sub_route (p : Bool) (d : Int) : SamePath p (3::route d) (route (d-1)) := by
  unfold route
  by_cases h : 0 < d
  · rw [show d.toNat=(d-1).toNat+1 by omega,show (-d).toNat=0 by omega,
      show (-(d-1)).toNat=0 by omega,List.replicate_succ]
    exact .rc _ _
  rw [show d.toNat=0 by omega,show (d-1).toNat=0 by omega,
    show (-(d-1)).toNat=(-d).toNat+1 by omega,List.replicate_succ]
  exact .rfl _ _

theorem Bent.represent (t : Bent i x j) (p : Bool) : SamePath p x (route (j-i)) := by
  induction t generalizing p with
  | nil => rw [Int.sub_self]; exact .rfl _ _
  | @up h k w _ ih =>
    refine (SamePath.cons 2 (ih _)).trans ?_
    rw [show k-h=k-(h+1)+1 by omega]
    exact add_route _ _
  | @down h k w _ ih =>
    refine (SamePath.cons 3 (ih _)).trans ?_
    rw [show k-h=k-(h-1)-1 by omega]
    exact sub_route _ _

theorem Bent.same (t : Bent i x j) (u : Bent i y j) (p : Bool) : SamePath p x y :=
  (t.represent p).trans (u.represent p).symm

theorem Track.same (t : Track i x j ms) (u : Track i y j ms) (p : Bool) : SamePath p x y := by
  induction t generalizing y p with
  | turns a =>
    cases u with
    | turns b => exact a.same b p
  | @step i x h a v j ys t _ _ ih =>
    cases u with
    | @step _ z _ _ b _ _ r _ tail =>
      exact ((t.same r p).post _).trans (SamePath.pre z (.cons a (ih tail _)))

theorem Bent.between (i j : Int) : ∃ w, Bent i w j := by
  by_cases a : i = j
  · subst j; exact ⟨[],.nil⟩
  by_cases b : i < j
  · obtain ⟨_,u⟩ := between (i+1) j
    exact ⟨_,.up u⟩
  obtain ⟨_,u⟩ := between (i-1) j
  exact ⟨_,.down u⟩
termination_by (i-j).natAbs
decreasing_by all_goals omega

end Morgan.DiskWords
