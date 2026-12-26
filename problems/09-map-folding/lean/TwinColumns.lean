import TwinRanks
import RoadSource

namespace Morgan.Bank.Road
open Comb Arches DiskWords

def last (r : Road) := 2*r.len+1
def ix (r : Road) (i : Nat) := if i ≤ r.len then i else r.last-i
def phase (r : Road) (i : Nat) := if i ≤ r.len then r.side i else !r.side (r.last-i)
def doubled (r : Road) : Road where
  len := r.last
  wall i b := twin (r.wall (r.ix i) b) (r.phase i) b
  dir i := if i ≤ r.len then r.dir i else !r.dir (r.last-i)

variable {r : Road} {i j : Nat} {a b : Bool}

theorem ix_limit (r : Road) (i : Nat) : r.ix i ≤ r.len := by
  unfold ix last
  split <;> omega

theorem opposite_phase (hi : i ≤ r.last) (hj : j ≤ r.last) (d : i ≠ j)
    (e : r.ix i = r.ix j) : r.phase j = !r.phase i := by
  unfold ix last at e
  unfold last at hi hj
  unfold phase last
  by_cases p : i ≤ r.len <;> by_cases q : j ≤ r.len <;> simp only [p,q,if_true,if_false,
    Bool.not_not] at e ⊢ <;> first | omega | rw [e] | rw [← e]

theorem Good.dual_unique (g : r.Good) (hi : i ≤ r.last) (hj : j ≤ r.last)
    (e : r.doubled.wall i a = r.doubled.wall j b) : i=j ∧ a=b := by
  change twin (r.wall (r.ix i) a) (r.phase i) a = twin (r.wall (r.ix j) b) (r.phase j) b at e
  obtain ⟨eq,rfl⟩ := g.unique (ix_limit ..) (ix_limit ..) (twin_eq e)
  refine ⟨?_,rfl⟩
  apply Classical.byContradiction
  intro h
  rw [opposite_phase hi hj h eq,← eq] at e
  exact twin_ne _ _ _ e

theorem Good.dual_seam (g : r.Good) (hi : i ≤ r.last) (hj : j ≤ r.last)
    (e : i ≠ j) : Apart (r.doubled.wall i false) (r.doubled.wall i true)
      (r.doubled.wall j false) (r.doubled.wall j true) := by
  simp only [doubled]
  by_cases n : r.ix i = r.ix j
  · rw [opposite_phase hi hj e n,← n]
    exact double_wall (g.ne (ix_limit ..) (ix_limit ..) (.inr (by decide))) _
  apply twin_apart (g.seam (ix_limit ..) (ix_limit ..) n) <;>
    exact g.ne (ix_limit ..) (ix_limit ..) (.inl n)

theorem Good.dual_face (g : r.Good) (i : Nat) :
    r.doubled.face i = r.face (r.ix i) := by
  have t := g.ne (ix_limit r i) (ix_limit r i) (.inr (show true ≠ false by decide))
  simp [face,doubled,twin_lt t]

theorem Good.dual_side (g : r.Good) (i : Nat) : r.doubled.side i = r.phase i := by
  unfold side
  rw [g.dual_face]
  unfold phase
  simp only [doubled,ix,side]
  split
  · rfl
  cases r.dir (r.last-i) <;> cases r.face (r.last-i) <;> rfl

theorem Good.phase_flip (g : r.Good) (l : i < r.last) :
    r.phase (i+1) = !r.phase i := by
  unfold last at l
  unfold phase last
  by_cases h : i < r.len
  · rw [if_pos (by omega),if_pos (by omega),g.flip h]
  by_cases f : i = r.len
  · rw [if_neg (by omega),if_pos (by omega),show 2*r.len+1-(i+1)=i by omega]
  have z := g.flip (i:=2*r.len+1-(i+1)) (by omega)
  rw [show 2*r.len+1-(i+1)+1=2*r.len+1-i by omega] at z
  rw [if_neg (by omega),if_neg (by omega),z,Bool.not_not]

theorem Good.read_copy (g : r.Good) (n : r.ix i ≠ r.ix j) :
    r.doubled.read i j =
      glyph true (r.doubled.dir i) (r.doubled.dir j)
        (decide (r.wall (r.ix i) false < r.wall (r.ix j) false) == !r.face (r.ix i)) := by
  have e := g.ne (a:=false) (b:=false) (ix_limit ..) (ix_limit ..) (.inl n)
  unfold read
  rw [g.dual_face]
  simp only [doubled,twin_lt e]

end Morgan.Bank.Road
