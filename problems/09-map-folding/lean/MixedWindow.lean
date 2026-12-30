import InteriorCuts
import BandClip

/-! Replacing a primitive active interval by a turn. The surrounding order after replacement need only be active. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


theorem ClearCut.equal_zero (a : r.ClearCut k) :
    r.EqualWind k 0 := by
  intro i v b
  rw [wind_zero,wind,crossing]
  split
  · next w => rw [a.left i w b,Int.sub_self,Int.mul_zero]
  · next w => rw [a.right i (by omega) v b,Int.mul_zero]

/-- Local primitivity together with a constant initial value
is exactly what is needed to apply the signed core formula
within the old interval. -/
theorem PrimitiveWindow.core (w : r.PrimitiveWindow i j) (c : r.Core)
    (h : r.ConstantAt i j i) : (r.sectionAt i (j+1)).Core := by
  have s := w.path c
  have a := (c.active.block_iff w.bound).mpr ((w.toWindow.uniform c.active).mp h)
  refine ⟨s.good,a,s.first,s.ends,s.bound,?_⟩
  intro k l u _ b
  have := s.on_edge (Nat.le_of_lt u) b.equal_zero
  omega

theorem Window.mixed_rise (w : r.Window i j) (c : r.Core)
    (z : r.ConstantAt i j i) (m : r.dir i ≠ r.dir j) :
    turn (r.letters i (j+1-i)) = 1 := by
  have d := section_rise r w.order w.last
  rw [section_lets] at d
  have s := c.active.enter (Nat.lt_of_le_of_lt w.order w.bound) w.first
  have t := c.active.leave w.bound w.last
  have f := z j w.order (Nat.le_refl _) w.last
  have g := w.equal j w.order (Nat.le_refl _) w.last
  have y : r.base i + r.base j=1 := by
    cases a : r.dir i <;> cases b : r.dir j <;> simp [base,a,b] at m ⊢
  omega

/-- A closing turn of rise one determines the sign in the open
row formula, regardless of which end is the positive one. -/
theorem closing_up (h : r.read 0 r.len = 2) : r.closing false= -1 := by
  change (if r.wall 0 false<r.wall r.len false then
    (if r.dir 0=r.face 0 then (1:Int) else -1) else
    -(if r.dir 0=r.face 0 then (1:Int) else -1)) = -1
  unfold read glyph at h
  cases p : r.dir 0 <;> cases q : r.dir r.len <;> cases f : r.face 0 <;>
    by_cases t : r.wall 0 false<r.wall r.len false <;> simp [p,q,f,t] at h ⊢

theorem PrimitiveWindow.zero_charge (w : r.PrimitiveWindow i j) (c : r.Core)
    (z : r.ConstantAt i j i) (m : r.dir i ≠ r.dir j) (v : r.read i (j+1)=2) :
    flow (r.dir i) (r.letters i (j+1-i)) = 0 := by
  have q := (w.core c z).open_charge
  have h : (r.sectionAt i (j+1)).read 0 (r.sectionAt i (j+1)).len = 2 := by
    change r.read (i+0) (i+(j+1-i)) = 2
    rw [Nat.add_zero,Nat.add_sub_of_le (by have := w.order;omega)]
    exact v
  rw [section_lets,w.toWindow.mixed_rise c z m,closing_up h] at q
  change flow (r.dir (i+0)) _ - 1 = -1 at q
  rw [Nat.add_zero] at q
  omega

theorem PrimitiveWindow.clip_turn (w : r.PrimitiveWindow i j) (c : r.Core)
    (z : r.ConstantAt i j i) (m : r.dir i ≠ r.dir j) (v : r.read i (j+1)=2)
    (d : r.Clip i (j+1)) (l : 0<i ∨ j+1<r.len)
    (s : ActiveBefore r.len) : r.Paper := by
  have a := w.core c z
  have t := w.bound
  have b := s _ (show (r.sectionAt i (j+1)).len < r.len by rw [section_size];omega)
    a.good a.active
  have y : (r.sectionAt i (j+1)).dir 0 = r.dir i := rfl
  have h := b.perfect (by rw [y,section_lets,w.zero_charge c z m v])
  rw [section_lets,show (r.sectionAt i (j+1)).base 0 = r.base i from rfl] at h
  apply d.used _ w.first w.last c.good c.active s
  constructor
  · rw [w.toWindow.mixed_rise c z m,v];rfl
  rw [v,marks,if_neg (by decide),marks]
  exact reheight ((r.base_pos i).trans (r.grade_pos i).symm) h

#print axioms PrimitiveWindow.clip_turn
end Morgan.Bank.Road
