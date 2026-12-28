import WindowCharge

/-! Changing the starting column subtracts a fixed vector from all
cuts. The differences of the covering counts are preserved even
when the section has a nonconstant boundary vector. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l x y : Nat}

theorem Window.total_law (w : r.Window i j) (a : r.Active) :
    (r.sectionAt i (j+1)).TotalLaw := by
  intro k h t
  rw [section_size] at h
  have b := w.bound
  have u : i+k<r.len := by omega
  have s : r.straight (i+k) := t
  have e := w.equal (i+k) (Nat.le_add_right _ _) (by omega) s
  have f := r.total_rest i k (j+1-i)
  rw [Nat.add_sub_of_le (by omega : i≤j+1)] at f
  change total ((r.rest i).signal k) (j+1-i) =
    if r.dir (i+k) then -r.weight (i+k) else 0
  rw [← (a _ u s).2]
  rw [wind,wind,crossing,if_neg (by omega),crossing,if_pos (by omega)] at e
  have m : r.paint (i+k) = 1 ∨ r.paint (i+k) = -1 := by
    unfold paint orientWall
    split <;> split <;> decide
  rcases m with m|m <;> simp only [m,Int.one_mul,Int.neg_mul] at e <;> omega

theorem Window.wind (w : r.Window i j) (a : r.Active)
    (h : k<(r.sectionAt i (j+1)).len) (t : (r.sectionAt i (j+1)).straight k)
    (x : Nat) :
    (r.sectionAt i (j+1)).wind x k =
      r.wind (i+x) (i+k) - r.wind i (i+k) := by
  have m := w.total_law a k h t
  rw [section_size] at h
  have b := w.bound
  have s : r.straight (i+k) := t
  have d : total ((r.sectionAt i (j+1)).signal k) (r.sectionAt i (j+1)).len =
      total (r.signal (i+k)) r.len := by
    rw [m,(a (i+k) (by omega) s).2]
    rfl
  have z : (r.sectionAt i (j+1)).paint k = r.paint (i+k) := rfl
  have f : total (r.signal (i+k)) (i+x) = total (r.signal (i+k)) i +
      total ((r.sectionAt i (j+1)).signal k) x := r.total_rest i k x
  unfold Road.wind crossing
  rw [if_neg (show ¬i+k<i by omega),f,d,z,← Int.mul_sub]
  by_cases v : k<x
  · rw [if_pos v,if_pos (by omega : i+k<i+x)]
    congr 1
    omega
  rw [if_neg v,if_neg (by omega : ¬i+k<i+x)]
  congr 1
  omega

/-- The index at a column can absorb any row-dependent offset.
What matters here is comparing two straight steps inside the
same section. -/
def ParallelCuts (r : Road) :=
  ∀ x, x≤r.len → ∀ y, y≤r.len → ∀ z : Int,
    (∀ i, i<r.len → r.straight i → r.traceAt x i-r.traceAt y i=z) →
      r.EqualWind x y

theorem section_trace (r : Road) (i j x k : Nat) :
    (r.sectionAt i j).traceAt x k =
      r.traceAt (i+x) (i+k) - total (r.around (i+x)) i := by
  have e : total (r.around (i+x)) (i+(k+1)) =
      total (r.around (i+x)) i + total ((r.sectionAt i j).around x) (k+1) := by
    induction k with
    | zero =>
      rw [total_step,total_step,total,Int.zero_add]
      rfl
    | succ k ih =>
      rw [← Nat.add_assoc,total_step,ih,total_step,Int.add_assoc]
      rfl
  rw [← Nat.add_assoc] at e
  have d : (r.sectionAt i j).lid x=r.lid (i+x) := rfl
  rw [traceAt,traceAt,d,e]
  split <;> split <;> omega

theorem Window.parallel (w : r.Window i j) (c : r.Core) :
    (r.sectionAt i (j+1)).ParallelCuts := by
  let q := r.sectionAt i (j+1)
  have l := w.order
  have b := w.bound
  have g : q.Good := c.good.sectionAt (by omega) b
  have p : q.straight 0 := by
    change r.straight (i+0)
    rw [Nat.add_zero]
    exact w.first
  have f : 0<q.len := by change 0<j+1-i;omega
  intro x u y v z e
  obtain ⟨k,h,t,a⟩ := g.still f p
  have z1 : ∀ l, l<q.len → q.straight l →
      2*(q.wind x l - q.wind y l + z) =
      r.indexAt (i+x) - r.indexAt (i+y) -
      2*(total (r.around (i+x)) i - total (r.around (i+y)) i) := by
    intro l m s
    have d := e l m s
    rw [section_trace,section_trace] at d
    have m1 : i+l<r.len := by change l<j+1-i at m; omega
    have a1 : i+x≤r.len := by change x≤j+1-i at u; omega
    have a2 : i+y≤r.len := by change y≤j+1-i at v; omega
    have t1 := c.index_eq m1 (show r.straight (i+l) from s) a1
    have t2 := c.index_eq m1 (show r.straight (i+l) from s) a2
    unfold q
    rw [w.wind c.active m s x,w.wind c.active m s y]
    omega
  have t1 := z1 k h t
  rw [a _ u,a _ v] at t1
  intro l m s
  have t2 := z1 l m s
  change q.wind x l=q.wind y l
  omega

#print axioms Window.parallel
end Morgan.Bank.Road
