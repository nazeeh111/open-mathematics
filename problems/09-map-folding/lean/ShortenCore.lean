import PullCuts

/-! Contracting an internal interval closed under the through relation cannot introduce a zero cut. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


theorem Sealed.core (s : r.Sealed i j) (d : r.Clip i (j+1))
    (c : r.Core) (l : 0<i) (h : j+1<r.len) (x : r.straight i) (y : r.straight j)
    (v : turn (r.letters i (j+1-i))=riseOf (r.read i (j+1))) :
    (r.clipped i (j+1)).Core := by
  have b := d.active_grade (d.level_grade v) x y c.good c.active
  have u : i+1 < (r.clipped i (j+1)).len := by simp only [clipped];omega
  have z : takeIndex i (j+1) 0=0 := if_pos (Nat.zero_le _)
  have t := d.last_index
  refine ⟨d.good c.good,b,?_,⟨by omega,?_⟩,by omega,?_⟩
  · rw [d.same_straight (by omega) (by omega),z]
    exact c.first
  · let m := (r.clipped i (j+1)).len - 1
    have a : m < (r.clipped i (j+1)).len := by unfold m;omega
    have f : m ≠ i := by unfold m;omega
    have e := (d.plain a f).1
    rw [show m+1=(r.clipped i (j+1)).len by unfold m;omega,t] at e
    rw [d.same_straight a f,show takeIndex i (j+1) m=r.len-1 by omega]
    exact c.ends.2
  intro k g o p w
  have m : 0 < takeIndex i (j+1) k := by have := d.strict g;omega
  have n : takeIndex i (j+1) k < r.len := by have := d.strict o;omega
  have q : r.straight (takeIndex i (j+1) k) := by
    by_cases f : k=i
    · rw [f,start_cut];exact x
    exact (d.same_straight o f).mp p
  exact c.joined _ m n q (s.pull d c.active b (Nat.le_of_lt o) w)

#print axioms Sealed.core

end Morgan.Bank.Road
