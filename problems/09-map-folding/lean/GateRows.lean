import GateCharge

/-! An opposite-wall count does not change along an interior turn. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

def rowTerm (r : Road) (a : Bool) (z j : Nat) :=
  r.chart.side j * bit (r.wall j a) z
def rowCount (r : Road) (a : Bool) (z : Nat) := insideSum (r.rowTerm a z) r.len
def oppositeCount (r : Road) (i : Nat) (a : Bool) := r.rowCount (!a) (r.wall i a)

theorem Good.row_pair (g : r.Good) (l : i<r.len) (m : j<r.len) (p : i%2=j%2)
    (a : Bool) :
    r.rowTerm (!a) (r.wall i a) j - r.rowTerm (!a) (r.wall (i+1) a) j +
      (r.rowTerm (!a) (r.wall i a) (j+1) - r.rowTerm (!a) (r.wall (i+1) a) (j+1)) = 0 := by
  have t := g.along (a:=!a) (b:=a) m l p.symm (.inr (by cases a <;> decide))
  have w := parallel t (g.ne (by omega) (by omega) (.inr (by cases a <;> decide)))
    (g.ne (by omega) l (.inr (by cases a <;> decide)))
    (g.ne m (by omega) (.inr (by cases a <;> decide)))
    (g.ne m l (.inr (by cases a <;> decide)))
  unfold rowTerm
  rw [g.side_drop m,Int.neg_mul,Int.neg_mul]
  have v := congrArg (fun z => r.chart.side j * z) w
  simp only [Int.mul_sub] at v
  omega

theorem Core.row_end (c : r.Core) (l : i<r.len) (p : i%2=0)
    (q : ¬r.straight i) (a : Bool) :
    r.rowTerm (!a) (r.wall i a) 0 - r.rowTerm (!a) (r.wall (i+1) a) 0 +
      (r.rowTerm (!a) (r.wall i a) r.len - r.rowTerm (!a) (r.wall (i+1) a) r.len) = 0 := by
  have g := c.good
  have w := parallel (c.row_apart l p q a (!a))
    (g.ne (by omega) (Nat.zero_le _) (.inr (by cases a <;> decide)))
    (g.ne (by omega) (Nat.le_refl _) (.inr (by cases a <;> decide)))
    (g.ne l (Nat.zero_le _) (.inr (by cases a <;> decide)))
    (g.ne l (Nat.le_refl _) (.inr (by cases a <;> decide)))
  have e (x y : Nat) (n : x≠y) : bit x y + bit y x=1 := by unfold bit;split <;> split <;> omega
  have s : bit (r.wall 0 (!a)) (r.wall i a) - bit (r.wall 0 (!a)) (r.wall (i+1) a) =
      bit (r.wall r.len (!a)) (r.wall i a) - bit (r.wall r.len (!a)) (r.wall (i+1) a) := by
    have x := e (r.wall i a) (r.wall 0 (!a)) (g.ne (by omega) (by omega) (.inr (by cases a <;> decide)))
    have y := e (r.wall i a) (r.wall r.len (!a)) (g.ne (by omega) (by omega) (.inr (by cases a <;> decide)))
    have v := e (r.wall (i+1) a) (r.wall 0 (!a)) (g.ne l (by omega) (.inr (by cases a <;> decide)))
    have u := e (r.wall (i+1) a) (r.wall r.len (!a)) (g.ne l (by omega) (.inr (by cases a <;> decide)))
    omega
  unfold rowTerm
  rw [c.side_end,← Int.mul_sub,← Int.mul_sub,s,Int.neg_mul]
  omega

theorem total_difference (f g : Nat → Int) (n : Nat) :
    total (fun j => f j - g j) n=total f n-total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total_step,ih];omega

theorem Core.next_count (c : r.Core) (l : i<r.len) (q : ¬r.straight i) (a : Bool) :
    r.oppositeCount i a = r.oppositeCount (i+1) a := by
  have h := inside_pair (i:=i) (n:=r.len)
    (f:=fun j => r.rowTerm (!a) (r.wall i a) j - r.rowTerm (!a) (r.wall (i+1) a) j)
    (g:=fun _ => 0) c.odd (fun _ u p => c.good.row_pair l u p.symm a)
    (fun _ _ _ => rfl) (fun p => c.row_end l p q a)
  rw [insideSum,total_difference,total_nil (fun _ _ => rfl)] at h
  unfold oppositeCount rowCount insideSum
  omega

end Morgan.Bank.Road
