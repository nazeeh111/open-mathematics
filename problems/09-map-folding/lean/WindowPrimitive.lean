import WindowRanks

/-! A return to the starting value need not be a return to zero.
A primitive interval has no such return. Restricting the road
translates its starting value to zero and preserves the angular
comparisons used to locate the terminal steps. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y : Nat}

structure PrimitiveWindow (r : Road) (i j : Nat) : Prop extends Window r i j where
  lt : i<j
  alone : ∀ x, i<x → x≤j → ¬r.EqualOn i j x i

structure PrimitivePath (r : Road) : Prop where
  good : r.Good
  totals : r.TotalLaw
  parallel : r.ParallelCuts
  first : r.straight 0
  ends : 0<r.len ∧ r.straight (r.len-1)
  bound : 1<r.len
  on_edge : ∀ {k}, k≤r.len → r.EqualWind k 0 → k=0 ∨ k=r.len

theorem Core.primitive (c : r.Core) : r.PrimitivePath :=
  ⟨c.good,c.active.total_law,fun _ x _ y _ f => c.trace_eq x y f,
   c.first,c.ends,c.bound,fun u v => c.on_edge u v⟩

theorem PrimitiveWindow.path (w : r.PrimitiveWindow i j) (c : r.Core) :
    (r.sectionAt i (j+1)).PrimitivePath := by
  have b := w.bound
  have l := w.lt
  refine ⟨c.good.sectionAt (by omega) b,w.total_law c.active,
    w.parallel c,?_,⟨?_,?_⟩,?_,?_⟩
  · change r.straight (i+0)
    rw [Nat.add_zero]
    exact w.first
  · rw [section_size];omega
  · change r.straight (i+(j+1-i-1))
    rw [show i+(j+1-i-1)=j by omega]
    exact w.last
  · rw [section_size]; omega
  intro k h z
  rw [section_size] at h ⊢
  by_cases m : k=0 ∨ k=j+1-i
  · exact m
  apply False.elim
  apply w.alone (i+k) (by omega) (by omega)
  intro n u v s
  have g := Nat.add_sub_of_le u
  have q : (r.sectionAt i (j+1)).straight (n-i) := by
    change r.straight (i+(n-i))
    rwa [g]
  have d : n-i<(r.sectionAt i (j+1)).len := by rw [section_size]; omega
  have f := z _ d q
  rw [wind_zero,w.wind c.active d q k,g] at f
  omega

theorem PrimitivePath.trace_eq (c : r.PrimitivePath)
    (u : x≤r.len) (v : y≤r.len) {a : Int}
    (h : ∀ i, i<r.len → r.straight i → r.traceAt x i-r.traceAt y i=a) :
    r.EqualWind x y := c.parallel x u y v a h

variable {s t : Nat}

theorem Door.same_outer (d : r.Door i j s t) (c : r.PrimitivePath)
    (u : r.dir s=true) (v : r.dir t=false) : r.EqualWind t s := by
  apply c.trace_eq (d.foot.bound d.lower) (d.start.bound d.upper)
    (a:=total (r.fringe s t) (i%2))
  intro k l p
  rw [outer_eq v,inner_eq u,d.equal c.good l p]

theorem Door.same_child (d : r.Door i j s t) (e : r.Door i x s y)
    (c : r.PrimitivePath) (u : r.dir t=false) (v : r.dir y=false) :
    r.EqualWind t y := by
  apply c.trace_eq (d.foot.bound d.lower) (e.foot.bound e.lower)
    (a:=total (r.fringe s t) (i%2)-total (r.fringe s y) (i%2))
  intro k l p
  rw [outer_eq v,outer_eq u,← d.equal c.good l p,← e.equal c.good l p]
  omega

#print axioms PrimitiveWindow.path
end Morgan.Bank.Road
