import CyclicCuts
import CompassEvents

namespace Morgan.Comb
open Sweep

theorem sum_shift {F G : Nat → Int} {l r a : Nat} (le : l ≤ r)
    (eq : ∀ i, l ≤ i → i < r → F i = G (i-l+a)) :
    total F r - total F l = total G (r-l+a) - total G a := by
  induction r with
  | zero =>
    have e : l = 0 := by omega
    subst l; simp
  | succ k ih =>
    by_cases e : l = k+1
    · subst l; simp
    have h := ih (by omega) (fun i a b => eq i a (by omega))
    rw [total_step,eq k (by omega) (by omega),
      show k+1-l+a = k-l+a+1 by omega,total_step]
    omega

theorem sum_reverse {F G : Nat → Int} {l r a : Nat} (le : l ≤ r)
    (eq : ∀ i, l ≤ i → i < r → F i = G (r-1-i+a)) :
    total F r - total F l = total G (r-l+a) - total G a := by
  induction r generalizing a with
  | zero =>
    have e : l = 0 := by omega
    subst l; simp
  | succ k ih =>
    by_cases e : l = k+1
    · subst l; simp
    have h := ih (a := a+1) (by omega)
      (fun i u v => by rw [eq i u (by omega),show k+1-1-i+a = k-1-i+(a+1) by omega])
    rw [total_step,eq k (by omega) (by omega),show k+1-1-k+a=a by omega,
      show k+1-l+a = k-l+(a+1) by omega]
    rw [total_step G a] at h
    omega

theorem rotate_sum {m k : Nat} {F G : Nat → Int} (hk : k < m)
    (eq : ∀ i, i < m → i ≠ k → F i = G (rot m k i - 1)) :
    total F m = F k + total G (m+1) - total G 2 := by
  have left := sum_shift (F := F) (G := G) (l := 0) (r := k) (a := m-k+1)
    (Nat.zero_le _) (by
      intro i _ hi
      rw [eq i (by omega) (by omega),rot,if_pos hi]
      congr 1; omega)
  have right := sum_shift (F := F) (G := G) (l := k+1) (r := m) (a := 2) hk (by
    intro i li hi
    rw [eq i hi (by omega),rot,if_neg (by omega)]
    congr 1; omega)
  rw [show total F 0 = 0 from rfl,show k-0+(m-k+1)=m+1 by omega] at left
  rw [total_step,show m-(k+1)+2=m-k+1 by omega] at right
  omega

theorem doubled_sum {n : Nat} {F G : Nat → Int} (p : 0 < n)
    (zero : G 0 = F 0) (endpt : G n = F n)
    (pairs : ∀ i, 0 < i → i < n → G i = F i + F (n+n-i)) :
    total F (n+n) = total G (n+1) := by
  have aux := sum_reverse (F := fun i => G i - F i) (G := F)
    (l := 1) (r := n) (a := n+1) p (by
      intro i h l
      dsimp only; rw [pairs i h l,show n-1-i+(n+1) = n+n-i by omega]; omega)
  have sub (k : Nat) : total (fun i => G i - F i) k = total G k - total F k := by
    induction k with
    | zero => rfl
    | succ i ih =>
      rw [total_step,total_step G,total_step F,ih]; omega
  rw [sub n,sub 1,show n-1+(n+1) = n+n by omega,total_step F n] at aux
  rw [total_step]
  have e : total G 1 = total F 1 := by simp [total,zero]
  omega

end Morgan.Comb
