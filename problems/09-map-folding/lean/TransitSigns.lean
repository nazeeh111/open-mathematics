import TransitRanks

namespace Morgan.Bank.Road
open Comb Sweep Arches

/-- Mark of a straight step, with north contributing one. -/
def paint (r : Road) (i : Nat) : Int :=
  if r.wall i false < r.wall (i+1) false then r.orientWall i else -r.orientWall i

def level (r : Road) (i : Nat) := r.base 0 + turn (r.letters 0 i)
def bill (r : Road) (i j : Nat) := r.chart.crossings i j

variable {r : Road} {i j k : Nat}

theorem Good.order_left (g : r.Good) (l : i ≤ r.len) :
    r.lo i ≤ r.wall i false ∧ r.wall i false ≤ r.hi i ∧ r.lo i < r.hi i :=
  ⟨Nat.min_le_left _ _,Nat.le_max_left _ _,g.order l⟩

theorem Good.child (g : r.Good) (l : i < r.len) (u : k < r.len)
    (p : r.straight i) (s : r.spans i k) : r.straight k := by
  have a := (g.separated l).mp p
  apply (g.separated u).mpr
  unfold Below at a ⊢
  unfold spans contains at s
  have := g.order (i:=k+1) u
  have := g.order (i:=k) (by omega)
  omega

theorem Good.align (g : r.Good) (l : i < r.len) (u : k < r.len)
    (p : r.straight i) (a : r.contains i k) (b : r.contains (i+1) (k+1)) :
    r.wall k false < r.wall (k+1) false ↔ r.wall i false < r.wall (i+1) false := by
  have h := (g.separated l).mp p
  have f := g.order_left (i:=i) (by omega)
  have x := g.order_left (i:=i+1) l
  have y := g.order_left (i:=k) (by omega)
  have z := g.order_left (i:=k+1) u
  unfold Below at h
  unfold contains at a b
  omega

theorem Good.anti (g : r.Good) (l : i < r.len) (u : k < r.len)
    (p : r.straight i) (a : r.contains i (k+1)) (b : r.contains (i+1) k) :
    r.wall k false < r.wall (k+1) false ↔ ¬ r.wall i false < r.wall (i+1) false := by
  have h := (g.separated l).mp p
  have f := g.order_left (i:=i) (by omega)
  have x := g.order_left (i:=i+1) l
  have y := g.order_left (i:=k) (by omega)
  have z := g.order_left (i:=k+1) u
  unfold Below at h
  unfold contains at a b
  omega

theorem Good.value (g : r.Good) (l : i < r.len) (u : k+1 < i)
    (p : r.straight i) (e : k%2=i%2) (s : r.spans i k) :
    r.bill i k = -(r.paint i * r.weight k) := by
  have t := (g.separated l).mp p
  have x := g.probe (i:=i) (j:=k) (by omega) (by omega) (by omega)
  have y := g.probe (i:=i) (j:=k+1) (by omega) (by omega) (by omega)
  simp only [bill,Board.crossings,e,if_true,Board.jump,weight,paint]
  rcases s with ⟨a,b⟩|⟨a,b⟩
  · have f := g.align l (by omega) p a b
    have d : ¬r.contains i (k+1) := fun h => no_both t (g.order (by omega)) h b
    rw [(x.resolve_right (fun w => w.1 a)).2,(y.resolve_left (fun w => d w.1)).2,
      Int.sub_zero]
    by_cases h : r.wall i false < r.wall (i+1) false <;> simp [f,h,Int.mul_neg,Int.neg_mul,Int.mul_comm]
  have f := g.anti l (by omega) p a b
  have d : ¬r.contains i k := fun h => no_both t (g.order (by omega)) h b
  rw [(x.resolve_left (fun w => d w.1)).2,(y.resolve_right (fun w => w.1 a)).2]
  by_cases h : r.wall i false < r.wall (i+1) false <;> simp [f,h,Int.mul_neg,Int.neg_mul,Int.mul_comm]

theorem Good.dead (g : r.Good) (l : i < r.len) (u : k+1 < i)
    (p : r.straight i) (d : ¬r.transit i k) : r.bill i k = 0 := by
  unfold bill Board.crossings
  split
  next e =>
    have t : r.chart.probe i k = r.chart.probe i (k+1) := by
      by_cases q : r.chart.probe i k = r.chart.probe i (k+1)
      · exact q
      exact (d ⟨e.symm,(g.offset l u p e).2.mp q⟩).elim
    simp [Board.jump,t]
  rfl

end Morgan.Bank.Road
