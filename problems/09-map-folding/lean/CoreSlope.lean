import PulseStairs
import PositiveSupport

/-! Sufficiency of a noncrossing system of balanced mixed pairs for an indecomposable active path. -/
namespace Morgan.Bank.Road
open Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

theorem Core.stair_tail (c : r.Core) (u : i<r.len) (t : r.straight i)
    (w : i<k) (d : k+n=r.len) (b : r.InRun (i+1) k) :
    Slope (r.peg i).after 1 (marks (r.level k) (r.letters k n)) := by
  induction n generalizing i k with
  | zero =>
    have q := c.ends.1
    have z := b (r.len-1) (by omega) c.ends.2
    have h : i=r.len-1 := by omega
    simp only [h,c.last_peg,letters,marks,Slope,Int.le_refl]
  | succ n ih =>
    rw [letters,marks]
    by_cases h : r.straight k
    · rw [if_pos ((is_pulse r k).mpr h)]
      have a : r.successive i k := ⟨w,by omega,t,h,b⟩
      have x := c.stairs a
      have v := ih (by omega : k<r.len) h (Nat.lt_succ_self k) (by omega) (fun _ _ _ => Iff.rfl)
      rw [level_step,mark_zero ((is_pulse r k).mpr h),Int.add_zero] at v
      exact ⟨show (r.peg i).after ≤ (r.peg k).before by omega,v⟩
    rw [if_neg (mt (is_pulse r k).mp h)]
    rw [← level_step]
    exact ih u t (by omega) (by omega) (b.trans (across_run h))

theorem Core.slope (c : r.Core) :
    Slope 1 1 (marks (r.base 0) r.word) := by
  have q := c.ends.1
  have z : r.level 0=r.base 0 := by rw [level,letters,show turn []=0 from rfl,Int.add_zero]
  have d : r.word=r.read 0 1 :: r.letters 1 (r.len-1) := by
    change r.letters 0 r.len=_
    exact congrArg (r.letters 0) (Nat.sub_add_cancel q).symm
  rw [d,← z,marks,if_pos ((is_pulse r 0).mpr c.first)]
  have y : r.level 1=r.level 0 :=
    (level_step r 0).trans (by rw [mark_zero ((is_pulse r 0).mpr c.first),Int.add_zero])
  refine ⟨show 1≤(r.peg 0).before by rw [r.start_peg]; exact Int.le_refl _,?_⟩
  have w := c.stair_tail (i:=0) (k:=1) (n:=r.len-1) q c.first (Nat.lt_succ_self 0)
    (by omega) (fun _ _ _ => Iff.rfl)
  rw [y] at w
  exact w

theorem Core.of_support (c : r.Core)
    (f : Supports (marks (r.base 0) r.word)) : r.Paper := f.paper c.slope

#print axioms Core.of_support

end Morgan.Bank.Road
