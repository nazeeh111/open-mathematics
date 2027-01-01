import ParitySum

/-! Counting improvements by inclusion. The order on pairs uses a
first count and then a second count restricted to its minimum. -/
namespace Ribbon

noncomputable section
open Classical

def cost (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | i+1 => cost P i + if P i then 1 else 0

variable {P Q : Nat → Prop} {i j n m : Nat}

theorem cost.le (e : ∀ i, i<n → P i → Q i) : cost P n≤cost Q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have u := ih (fun i l => e i (by omega))
    have t := e n (by omega)
    simp only [cost]
    by_cases a : P n
    · rw [if_pos a,if_pos (t a)];omega
    rw [if_neg a];omega

theorem cost.lt (e : ∀ i, i<n → P i → Q i) (l : i<n) (a : ¬ P i) (b : Q i) :
    cost P n < cost Q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have u := fun i (l : i<n) => e i (by omega)
    have t := e n (by omega)
    simp only [cost]
    by_cases z : i=n
    · subst i
      have := cost.le u
      rw [if_neg a,if_pos b];omega
    have := ih u (by omega)
    by_cases g : P n
    · rw [if_pos g,if_pos (t g)];omega
    rw [if_neg g];omega

def count2 (p : Nat → Nat → Prop) (n : Nat) :=
  cost (fun a => p (a/n) (a%n)) (n*n)

theorem count2.lt {P Q : Nat → Nat → Prop}
    (e : ∀ i j, i<n → j<n → P i j → Q i j)
    (l : i<n) (u : j<n) (a : ¬ P i j) (b : Q i j) : count2 P n<count2 Q n := by
  have t : 0<n := by omega
  have w : i*n+j<n*n := by
    have d := Nat.mul_le_mul_right n l
    rw [Nat.succ_mul] at d;omega
  have x : (i*n+j)/n=i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ t,Nat.div_eq_of_lt u,Nat.zero_add]
  have y : (i*n+j)%n=j := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt u]
  apply cost.lt _ w
  · simpa [x,y] using a
  · simpa [x,y] using b
  intro k d
  exact e _ _ ((Nat.div_lt_iff_lt_mul t).mpr d) (Nat.mod_lt _ t)

end

end Ribbon
