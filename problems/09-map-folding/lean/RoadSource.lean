import Road

namespace Morgan.Bank
open Sweep Comb Arches DiskWords ThreeRows.Rectangles

def row (a : Bool) : Nat := if a then 1 else 0

theorem row_lt (a : Bool) : row a < 2 := by cases a <;> decide

variable {v : Strip} {i j : Nat}

def Rooted.road (a : Rooted v) : Road where
  len := v.n-1
  wall i t := a.r ⟨row t,i⟩
  dir := v.dir

theorem Rooted.limit (a : Rooted v) (l : i ≤ a.road.len) : i < v.n := by
  change i ≤ v.n-1 at l
  have := a.agree.nonempty
  omega

theorem Rooted.good (a : Rooted v) : a.road.Good := by
  constructor
  · intro i j u w l h eq
    have ins (k : Nat) (t : Bool) (b : k ≤ a.road.len) : Inside a.m ⟨row t,k⟩ := by
      unfold Inside
      rw [a.agree.rows,a.agree.cols]
      exact ⟨row_lt _,a.limit b⟩
    have e := a.valid.unique _ _ (ins _ u l) (ins _ w h) eq
    obtain ⟨r,b⟩ := Point.mk.inj e
    exact ⟨b,by revert r; cases u <;> cases w <;> decide⟩
  · intro i j l h e
    exact a.seam (a.limit l) (a.limit h) e
  · intro i j u w l h f e
    have z (k : Nat) (t : Bool) (b : k < a.road.len) := Edge.across (m:=a.m) (r:=row t)
      (c:=k) (by rw [a.agree.rows]; exact row_lt _) (by rw [a.agree.cols]; exact a.limit b)
    have su := z i u l
    have sw := z j w h
    rw [f] at su
    change Apart (a.r ⟨row u,i⟩) (a.r ⟨row u,i+1⟩) (a.r ⟨row w,j⟩) (a.r ⟨row w,j+1⟩)
    have aux (k n : Nat) (m : k ≤ a.road.len) (o : n ≤ a.road.len)
        (q : k=n → i=j) :
        a.r ⟨row u,k⟩ ≠ a.r ⟨row w,n⟩ := by
      intro t
      have eq := a.valid.unique _ _
        ⟨by rw [a.agree.rows]; exact row_lt _,by rw [a.agree.cols]; exact a.limit m⟩
        ⟨by rw [a.agree.rows]; exact row_lt _,by rw [a.agree.cols]; exact a.limit o⟩ t
      obtain ⟨r,b⟩ := Point.mk.inj eq
      exact e.elim (· (q b)) (fun z => z (by revert r; cases u <;> cases w <;> decide))
    apply apart_of a.valid su sw (ends_of ..) (ends_of ..) <;>
      apply aux <;> omega
  intro i l
  have z := a.legal.reverse i (show i+1 < v.n from a.limit l)
  change (if v.dir (i+1) = a.road.face (i+1) then (1:Int) else -1) =
    -(if v.dir i = a.road.face i then (1:Int) else -1) at z
  change (v.dir (i+1) == a.road.face (i+1)) = !(v.dir i == a.road.face i)
  revert z
  cases v.dir i <;> cases v.dir (i+1) <;> cases a.road.face i <;> cases a.road.face (i+1) <;>
    decide

theorem Rooted.roadRoot (a : Rooted v) : a.road.root 0 := by
  intro i l g
  exact Nat.not_lt_of_le (a.start i (a.limit l)) g.1

theorem Rooted.code (a : Rooted v) (l : i < a.road.len) :
    a.road.read i (i+1) = glyph true (v.dir i) (v.dir (i+1)) (v.hit i) := by
  have h := a.valid.rises _ _ _ (Edge.across (m:=a.m) (r:=0) (c:=i)
    (by rw [a.agree.rows]; decide) (by rw [a.agree.cols]; exact a.limit l))
  have e : decide (a.r ⟨0,i⟩ < a.r ⟨0,i+1⟩) = a.m.east 0 i := by
    cases s : a.m.east 0 i <;> simp [early,late,s] at h ⊢ <;> omega
  have m := wall_face a.agree a.valid (i:=i) (a.limit (Nat.le_of_lt l))
  change a.road.face i = _ at m
  change glyph true (v.dir i) (v.dir (i+1))
    (decide (a.r ⟨0,i⟩ < a.r ⟨0,i+1⟩) == !a.road.face i) = _
  rw [e,m,Bool.not_not,a.agree.top i (a.limit l)]

end Morgan.Bank
