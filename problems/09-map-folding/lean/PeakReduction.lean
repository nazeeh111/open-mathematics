import RoadIntervals

/-! Simultaneous descent on open paths and visible paths arriving
at the prescribed base height. A positive apex in the wrong place,
or a negative maximal column, permits further subdivision. -/
namespace Morgan.Bank.Road
open Comb DiskWords

variable {r : Road} {k : Nat}

theorem split_right (l : k ≤ r.len) (h : r.Reaches) (a : (r.front k).Reaches) :
    (r.rest k).Reaches := by
  have e := grades l
  rw [reaches_grade.mp h,reaches_grade.mp a] at e
  have f : (r.front k).base (r.front k).len = r.base k := rfl
  have p : (r.rest k).base (r.rest k).len = r.base r.len := by
    change r.base (k+(r.len-k))=_
    rw [Nat.add_sub_of_le l]
  rw [reaches_grade,p]
  omega

theorem split_left (l : k ≤ r.len) (h : r.Reaches) (b : (r.rest k).Reaches) :
    (r.front k).Reaches := by
  have e := grades l
  rw [reaches_grade.mp h,reaches_grade.mp b] at e
  have f : (r.front k).base (r.front k).len = r.base k := rfl
  have p : (r.rest k).base (r.rest k).len = r.base r.len := by
    change r.base (k+(r.len-k))=_
    rw [Nat.add_sub_of_le l]
  rw [reaches_grade,f]
  omega

def Smaller (r : Road) := ∀ s : Road, s.len < r.len → s.Good → s.Exteriors ∧ s.OuterLeaf

theorem Good.by_pole (g : r.Good) (ih : r.Smaller) : r.OuterLeaf := by
  intro u w a
  have h : r.Reaches := g.angle u w
  by_cases j : r.len ≤ 1
  · have b := tiny j h
    rwa [Through,if_pos a] at b
  obtain ⟨k,l,m,v⟩ := extremal (show 1<r.len by omega)
  have d := Nat.le_of_lt m
  have f := g.front d
  have b := g.rest d
  obtain ⟨y,z⟩ := toLeaf w l m v
  have x : (r.front k).Visible :=
    ⟨fun i _ t => u i (Nat.le_trans (Nat.le_of_lt t) d),
      fun i s t => v i s (Nat.lt_trans t m)⟩
  have p : (r.rest k).dir (r.rest k).len=true := by
    change r.dir (k+(r.len-k))=_
    rwa [Nat.add_sub_of_le d]
  have e := (ih (r.front k) m f).1 x l (split_left d h (b.angle y z))
  exact joinOpen d ((ih (r.rest k) (by change r.len-k < r.len; omega) b).2 y z p) e

theorem Good.by_peaks (g : r.Good) (ih : r.Smaller) (op : PeakPaths) :
    r.Exteriors := by
  intro v l h
  by_cases j : r.len ≤ 1
  · exact tiny j h
  have m : 1 < r.len := by omega
  have a := reaches_grade.mp h
  cases p : r.dir r.len with
  | true =>
    exact from_leaf g v (by simpa [base,p] using a) m (fun s d b => (ih s d b).2) p
  | false =>
    have c : r.grade = 2 := by simpa [base,p] using a
    by_cases b : ∃ i, 0 < i ∧ i < r.len ∧ r.maximal i ∧ (r.front i).Reaches
    · obtain ⟨k,t,u,d,q⟩ := b
      have s := Nat.le_of_lt u
      have w := (v.both t u d).1
      have x := v.rightPart t u d
      exact joinThrough s ((ih (r.front k) u (g.front s)).1 w t q)
        ((ih (r.rest k) (by change r.len-k < r.len; omega) (g.rest s)).1 x
          (show 0 < r.len-k by omega) (split_right s h q))
    rw [Through,if_neg (by rw [p]; decide)]
    apply op r g v m p c
    intro k t u d
    have n : ¬ (r.front k).Reaches := fun z => b ⟨k,t,u,d,z⟩
    have f : (r.front k).base (r.front k).len = r.base k := rfl
    rw [reaches_grade,f] at n
    cases e : r.dir k with
    | false =>
      have z := g.fork v t u d (by simp [base,c,e])
      exact (n (by simp [z.1,c,base,e])).elim
    | true =>
      refine ⟨rfl,?_⟩
      exact ((g.front (Nat.le_of_lt u)).classify (v.both t u d).1 t).resolve_left
        (by simpa [base,e] using n)

theorem solve_of (op : PeakPaths) (r : Road) (g : r.Good) : r.Exteriors ∧ r.OuterLeaf := by
  generalize eq : r.len = n
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    have h : r.Smaller := fun s l b => ih s.len (by omega) s b rfl
    exact ⟨g.by_peaks h op,g.by_pole h⟩

theorem open_of_peaks (op : PeakPaths) : OpenPaths := by
  intro r g h b p
  exact toOpen.mpr ((solve_of op r g).2 h b p)

end Morgan.Bank.Road

namespace Morgan.Packed
open Bank ThreeRows.Rectangles ThreeRows.Bounded.Bits

theorem from_peaks (op : Road.PeakPaths) (w : Word)
    (h : atHeight 2 w) : Boundary.marked w :=
  from_paths (Road.open_of_peaks op) w h

end Morgan.Packed
