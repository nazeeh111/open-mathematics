import StairRecords

/-! A closed formula counts all tiles of each orientation in a
record. Doubling the totals avoids any rounding of signed slopes. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Finset AxisChange Fifteen

namespace Run

def twice (r : Run) (t : Bool) : ℤ :=
  if r.turned=t then
    let n := (r.times:ℤ)
    (2*n*r.cols.c+r.cols.slope*n*(n-1))*r.rows
  else 0

private theorem count (f : Form) (n : ℕ) :
    2*(∑ i : Fin n, f.eval i.val)=2*(n:ℤ)*f.c+f.slope*n*((n:ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have val (i : Fin n) : i.castSucc.val=i.val := rfl
    simp only [val,Fin.val_last,Nat.cast_succ]
    unfold Form.eval at *
    linarith only [ih]

theorem valid (r : Run) (i : Fin r.times) :
    0≤(i.val:ℤ) ∧ (i.val:ℤ)≤r.last := by
  have := i.isLt
  unfold last
  omega

theorem count_twice {r : Run} {W H a b : ℕ} (h : r.check W H a b=true) (t : Bool) :
    2*((∑ i : Fin r.times, (r.grid b i.val).count t:ℕ):ℤ)=r.twice t := by
  by_cases e : r.turned=t
  · have each (i : Fin r.times) :
        (((r.grid b i.val).count t:ℕ):ℤ)=r.cols.eval i.val*r.rows := by
      have eq := (to_integer h (r.valid i).1 (r.valid i).2).2.2.1
      rw [Block.count,if_pos (show (r.grid b i.val).turned=t from e),Nat.cast_mul,eq]
      rfl
    rw [Nat.cast_sum,sum_congr rfl (fun i _ => each i),← sum_mul,← mul_assoc,count,
      twice,if_pos e]
  · simp [grid,Block.count,twice,e]

end Run

variable {m a b W H : ℕ} {R : Fin m → Run}

def expand (R : Fin m → Run) (b : ℕ) (i : Σ z, Fin (R z).times) :=
  (R i.1).grid b i.2.val

theorem total (good : ∀ z, (R z).check W H a b=true) (t : Bool) :
    2*((∑ i, (expand R b i).count t:ℕ):ℤ)=∑ z, (R z).twice t := by
  rw [Fintype.sum_sigma,Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun i _ => Run.count_twice (good i) t

#print axioms Run.count_twice
#print axioms total
end PalletLoading.Support.Sampling.Profile.Runs
