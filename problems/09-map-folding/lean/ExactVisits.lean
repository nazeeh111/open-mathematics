import MeasuredDecision

/-!
# Exact charge for the rectangular schedule

Every address, including an unused one at the right edge of the
table, costs one visit. For a fitting interval of length j the six
scans have j candidate indices each. These are scheduled charges.
A short-circuiting evaluator may avoid testing many of the indices.
-/
namespace Morgan.Chart.Work
open ThreeRows.Bounded.Bits ThreeRows.Rectangles Packed

theorem in_row (t : Tape) (Z : Test) (L n : Nat) (b : Rows) (k : Nat) :
    (build (slot t Z L n b) k).visits = k + min k (L+1-n)*(6*n) := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    rw [build]
    dsimp only
    rw [ih,slot]
    split
    next h =>
      rw [Nat.min_eq_left (show k≤L+1-n by omega),
        Nat.min_eq_left (show k+1≤L+1-n by omega),Nat.succ_mul k (6*n)]
      simp only [cell_visits];omega
    next h =>
      rw [Nat.min_eq_right (show L+1-n≤k by omega),
        Nat.min_eq_right (show L+1-n≤k+1 by omega)]
      dsimp only;omega

theorem row_count (t : Tape) (Z : Test) (L n : Nat) (b : Rows) (l : n≤L) :
    (row t Z L n b).visits + n*(6*n) = L+1 + (L+1)*(6*n) := by
  rw [row,in_row,Nat.min_eq_right (Nat.sub_le _ _),Nat.add_assoc,←Nat.add_mul,
    Nat.sub_add_cancel (by omega)]

theorem grid_count (t : Tape) (Z : Test) (L n : Nat) (l : n≤L) :
    (grid t Z L n).visits + (2*n*L + 2*n*n*n + 2*n) =
      3*n*n*L + 6*n*n := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    have i := ih (by omega)
    have r := row_count t Z L n (grid t Z L n).value (by omega)
    rw [grid]
    dsimp only
    simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
      Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at i r ⊢
    simp only [← Nat.mul_assoc] at i r ⊢
    clear ih
    omega

theorem chart_count (t : Tape) (m : Nat) :
    (computed t m).visits = 4*m*m*m + 2*m*m + 1 := by
  have a := grid_count t (balanced (totals t (2*m))) (2*m) m (by omega)
  simp only [computed,(prefix_value t (2*m)).1,(prefix_value t (2*m)).2]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at a ⊢
  simp only [← Nat.mul_assoc] at a ⊢
  omega

theorem charge_probe (p : Nat → Measured Bool) (n d : Nat)
    (h : ∀ i, (p i).visits=d) : (probe p n).visits=n*(d+1) := by
  induction n with
  | zero => simp [probe]
  | succ n ih => simp only [probe,ih,h,Nat.succ_mul]

theorem cut_count (w : Word) (b : Rows) (l : 0<columns w) :
    (probe (atCut w b) (2*columns w)).visits=(2*columns w)^2 := by
  have h : ∀ i, (atCut w b i).visits=2*columns w-1 := by
    intro i
    simp only [atCut,splitScan,loop_visits]
  rw [charge_probe _ _ _ h,Nat.sub_add_cancel (by omega),Nat.pow_two]

theorem exact_visits (w : Word) :
    let m := 2*columns w
    (decision w).visits = if localTest w then
      4*m^3+3*m^2+columns w+1 else (columns w-1)+1 := by
  have h : (checkLocal w).visits=columns w-1+1 := by simp only [checkLocal,loop_visits]
  simp only [decision,check_value]
  split
  next p =>
    have l := ((local_iff w).mp p).1
    simp only [h,chart_count,cut_count _ _ l,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    omega
  exact h

#print axioms exact_visits
end Morgan.Chart.Work
