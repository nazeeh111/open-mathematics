import RoadPoles
import OpeningBridge

/-! A sufficient contour theorem restricted to intervals with no
positive maximal interior column. Its premise is purely about ranks. -/
namespace Morgan.Bank
open Comb Sweep DiskWords

namespace Road

def Irreducible (r : Road) := ∀ k, 0 < k → k < r.len → r.maximal k → r.dir k = false

def ExposedPaths := ∀ r : Road, r.Good → r.Visible → 0 < r.len → r.grade=0 →
  r.Irreducible → Upper r.openWord

theorem Good.reduce (s : ExposedPaths) (r : Road) (g : r.Good)
    (v : r.Visible) (l : 0 < r.len) (q : r.grade=0) : Upper r.openWord := by
  generalize e : r.len = n
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    by_cases x : ∃ k, 0 < k ∧ k < r.len ∧ r.maximal k ∧ r.dir k = true
    · obtain ⟨k,t,m,a,p⟩ := x
      have b := Nat.le_of_lt m
      obtain ⟨u,w⟩ := v.both t m a
      obtain ⟨f,z⟩ := g.fork v t m a (by simp [q,base,p])
      have i := ih k (by omega) (r.front k) (g.front b) u t (f.trans q) rfl
      have j := ih (r.len-k) (by omega) (r.retreat k) (g.retreat b) w
        (show 0 < r.len-k by omega) (z.trans q) rfl
      rw [g.fork_word b p]
      exact i.join j.rev
    apply s r g v l q
    intro k a b c
    cases e : r.dir k
    · rfl
    exact (x ⟨k,a,b,c,e⟩).elim

theorem turn_cons (a : Nat) (w : Word) : turn (a::w) = riseOf a + turn w := rfl

theorem full_turn (v : Strip) (i k : Nat) : turn (journey v i k) = -1 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [journey,turn_cons,turn_app,ih]
    cases v.dir i <;> cases v.dir (i+1) <;> cases v.hit i <;> decide

end Road

theorem Rooted.from_exposed {v : Strip} (a : Rooted v) (s : Road.ExposedPaths) :
    Arm (segment v) := by
  have p : a.road.dir 0=false := a.neg
  obtain ⟨u,w⟩ := a.good.both a.roadRoot p
  have b : a.road.doubled.Visible :=
    ⟨fun i _ h => u i (Nat.le_of_lt h),fun i l h => w i l (Nat.le_of_lt h)⟩
  have f : a.road.doubled.dir 0 = false := by simp [Road.doubled,p]
  have z : a.road.doubled.dir a.road.doubled.len = true := by
    simp [Road.doubled,p,show ¬a.road.last ≤ a.road.len by unfold Road.last; omega]
  have q : a.road.doubled.grade=0 := by
    rw [Road.grade,a.doubled_word,segment,Road.full_turn]
    simp [Road.base,z,f]
  have h := Road.Good.reduce s _ a.good.double b (by show 0 < 2*a.road.len+1; omega) q
  simpa [Road.openWord,Road.pad,f,z,a.doubled_word,Arm] using h

end Morgan.Bank

namespace Morgan.Packed
open Bank ThreeRows.Rectangles ThreeRows.Bounded.Bits

theorem from_exposed (op : Road.ExposedPaths) (w : Word)
    (h : atHeight 2 w) : Boundary.marked w := by
  obtain ⟨n,l,f⟩ := (at_two w).mp h
  have ok := local_checks (w:=w) l f
  have a := agreement (w:=w) n l ok
  apply recognize l ok
  obtain ⟨r,t⟩ := f
  obtain ⟨k,b,⟨p⟩,⟨q⟩⟩ := Bank.splitAt a t
  exact together b (p.from_exposed op) (q.from_exposed op)

end Morgan.Packed
