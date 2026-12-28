import GateDensity
import RunLinks

/-! Signed counts at a rank threshold. Each count omits the two end columns. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

def coverage (r : Road) (z j : Nat) :=
  r.rowTerm true z j-r.rowTerm false z j

def LevelFree (r : Road) (z : Nat) :=
  ∀ i, i<r.len → r.straight i → insideSum (r.coverage z) (i+1)=0

def Beside (r : Road) (z k : Nat) (a : Bool) :=
  ∀ j, 0<j → j<r.len → ∀ b, j≠k ∨ b≠a →
    bit (r.wall j b) z = bit (r.wall j b) (r.wall k a)

theorem Beside.at_wall (r : Road) (k : Nat) (a : Bool) : r.Beside (r.wall k a) k a :=
  fun _ _ _ _ _ => rfl

theorem Beside.stable (s : r.Beside z k a) (b : 0<r.len) :
    r.rowCount (!a) z = r.oppositeCount k a := by
  apply inside_same b
  intro j l m
  unfold rowTerm
  rw [s j l m _ (.inr (by cases a <;> decide))]

theorem Good.fiber (g : r.Good) (l : k≤r.len) (m : j≤r.len) (e : j≠k) (a : Bool) :
    r.coverage (r.wall k a) j = r.around k j := by
  have w := through_wall (a:=a) g m l e
  have x := g.ne (a:=true) (b:=a) m l (.inl e)
  have y := g.ne (a:=false) (b:=a) m l (.inl e)
  unfold coverage rowTerm
  rw [← Int.mul_sub]
  by_cases h : r.contains j k
  · have t := w.mpr h
    have o : bit (r.wall j true) (r.wall k a) - bit (r.wall j false) (r.wall k a) =
        r.orientWall j := by
      rw [← g.cross_bit m]
      unfold inside at t
      unfold bit
      (repeat' split) <;> omega
    rw [o,Int.mul_comm,side_times_face,on_shadow h];rfl
  have t := mt w.mp h
  have o : bit (r.wall j true) (r.wall k a) - bit (r.wall j false) (r.wall k a) = 0 := by
    unfold inside at t
    unfold bit
    split <;> split <;> omega
  rw [off_shadow h,o,Int.mul_zero]

theorem Beside.cover (s : r.Beside z k a) (g : r.Good) (l : k≤r.len)
    (b : 0<j) (m : j<r.len) (e : j≠k) : r.coverage z j = r.around k j := by
  rw [← g.fiber l (Nat.le_of_lt m) e a]
  unfold coverage rowTerm
  rw [s j b m _ (.inl e),s j b m _ (.inl e)]

theorem total_spot (v : Int) (k n : Nat) :
    total (fun j => if j=k then v else 0) n = if k<n then v else 0 := by
  by_cases d : k<n
  · rw [total_one d (fun _ _ f => if_neg f),if_pos d]
    simp
  rw [if_neg d]
  exact total_nil (fun _ l => if_neg (by omega))

theorem Beside.prefix (s : r.Beside z k a) (g : r.Good) (u : 0<k) (l : k<r.len)
    (m : i<r.len) : insideSum (r.coverage z) (i+1) =
      insideSum (r.around k) (i+1) + if k≤i then r.coverage z k else 0 := by
  let f := fun j => if j=k then r.coverage z k else 0
  have t : insideSum f (i+1) = if k≤i then r.coverage z k else 0 := by
    unfold insideSum f
    rw [total_spot]
    simp [Nat.lt_succ_iff,show 0≠k by omega]
  rw [← t,← inside_add]
  apply inside_same (by omega)
  intro j x y
  by_cases e : j=k
  · subst j
    simp [f,off_shadow (show ¬r.contains k k by unfold contains;omega)]
  simp [s.cover g (Nat.le_of_lt l) x (by omega) e,f,e]

theorem cover_sides (r : Road) (k z : Nat) :
    r.coverage z k=r.lid k ∨ r.coverage z k= -r.base k := by
  change (if r.dir k=r.face k then (1:Int) else -1)*bit (r.wall k true) z -
    (if r.dir k=r.face k then (1:Int) else -1)*bit (r.wall k false) z = r.lid k ∨
    (if r.dir k=r.face k then (1:Int) else -1)*bit (r.wall k true) z -
    (if r.dir k=r.face k then (1:Int) else -1)*bit (r.wall k false) z = -r.base k
  by_cases h : r.wall k true < r.wall k false <;> cases d : r.dir k <;>
    simp [face,h,lid,base,d,bit] <;> (repeat' split) <;> omega

end Morgan.Bank.Road
