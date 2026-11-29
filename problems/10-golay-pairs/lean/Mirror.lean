import Golay

namespace Golay

private def sumFirst (f : Row) (m : Nat) : Int := ((List.range m).map f).sum

private theorem sum_snoc (xs : List Int) (v : Int) : (xs ++ [v]).sum = xs.sum + v := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Int.add_assoc]

private theorem sumFirst_succ (f : Row) (m : Nat) :
    sumFirst f (m+1) = sumFirst f m + f m := by
  simp [sumFirst, List.range_succ, sum_snoc]

private theorem shifted_sumFirst (x : Row) (k m : Nat) :
    sumFirst (fun i => x (i+k)) (m+1) =
      x k + sumFirst (fun i => x (i+(k+1))) m := by
  induction m with
  | zero => simp [sumFirst, List.range_succ]
  | succ m ih =>
    rw [sumFirst_succ, ih, sumFirst_succ]
    rw [show m+1+k = m+(k+1) by omega]
    omega

/-- For binary signs, ab and a+b−1 agree modulo four. -/
private theorem linearize (n k m : Nat) (x : Row) (hb : binary n x) (hm : m+k ≤ n) :
    (sumFirst (fun i => x i * x (i+k)) m + m -
     sumFirst x m - sumFirst (fun i => x (i+k)) m) % 4 = 0 := by
  induction m with
  | zero => simp [sumFirst]
  | succ m ih =>
    have hi := ih (by omega)
    repeat' rw [sumFirst_succ]
    have localSign : (x m * x (m+k) + 1 - x m - x (m+k)) % 4 = 0 := by
      rcases hb m (by omega) with h | h <;> rcases hb (m+k) (by omega) with h' | h' <;>
        rw [h,h'] <;> decide
    omega

private theorem endpoint (n k : Nat) (x : Row) (hb : binary n x) (hk : k < n) :
    (corr n k x - corr n (k+1) x + 1 - x (n-1-k) - x k) % 4 = 0 := by
  let m := n-1-k
  have h1 := linearize n k (m+1) x hb (by dsimp [m]; omega)
  have h2 := linearize n (k+1) m x hb (by dsimp [m]; omega)
  rw [sumFirst_succ x, shifted_sumFirst] at h1
  change (sumFirst (fun i => x i*x (i+k)) (n-k) -
      sumFirst (fun i => x i*x (i+(k+1))) (n-(k+1)) + 1 - x m - x k) % 4 = 0
  rw [show n-k = m+1 by dsimp [m]; omega, show n-(k+1) = m by dsimp [m]; omega]
  omega

private theorem positive_mirror (n k : Nat) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (hk : 0 < k) (kn : k < n) :
    (x k = y k) ↔ x (n-1-k) ≠ y (n-1-k) := by
  have ca := hc k hk kn
  have cb : corr n (k+1) x + corr n (k+1) y = 0 := by
    by_cases h : k+1 < n
    · exact hc _ (by omega) h
    · simp [corr, show n-(k+1) = 0 by omega]
  have ex := endpoint n k x hx kn
  have ey := endpoint n k y hy kn
  have hm : (x k + y k + x (n-1-k) + y (n-1-k) - 2) % 4 = 0 := by omega
  clear ca cb ex ey hc
  rcases hx k kn with h | h <;> rcases hy k kn with h' | h' <;>
    rcases hx (n-1-k) (by omega) with t | t <;>
    rcases hy (n-1-k) (by omega) with t' | t' <;> omega

/-- At each pair of mirror positions, exactly one position is an agreement.
This follows from the ordinary, nonwrapping binary Golay predicates. -/
theorem mirror_agreement (n : Nat) (hn : 1 < n) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (k : Nat) (kn : k < n) : (x k = y k) ↔ x (n-1-k) ≠ y (n-1-k) := by
  by_cases hk : 0 < k
  · exact positive_mirror n k x y hx hy hc hk kn
  · have h := positive_mirror n (n-1) x y hx hy hc (by omega) (by omega)
    rw [Nat.sub_self] at h
    have : k = 0 := by omega
    subst k
    simp only [Nat.sub_zero]
    omega

theorem even_length_of_complementary (n : Nat) (hn : 1 < n) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) : n % 2 = 0 := by
  apply Classical.byContradiction
  intro odd
  have h := mirror_agreement n hn x y hx hy hc (n/2) (by omega)
  rw [show n-1-n/2 = n/2 by omega] at h
  by_cases agree : x (n/2) = y (n/2)
  · exact h.mp agree agree
  · exact agree (h.mpr agree)

#print axioms even_length_of_complementary
#print axioms mirror_agreement

end Golay
