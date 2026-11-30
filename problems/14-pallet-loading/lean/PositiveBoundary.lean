import Mathlib.Algebra.Group.Basic

/-! Positive commutator decompositions in an arbitrary group. These lemmas
formalize the constructive factor-expansion and identity-padding step only;
they do not formalize the tile-group quotient or its geometric interpretation. -/
namespace PositiveBoundary
variable {G : Type*} [Group G]

def comm (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- An ordered product of exactly n positive conjugates of c. -/
inductive Factors (c : G) : ℕ → G → Prop
  | nil : Factors c 0 1
  | cons {n z} (g : G) : Factors c n z →
      Factors c (n + 1) ((g * c * g⁻¹) * z)

 theorem Factors.mul {c z w : G} {n k : ℕ}
    (h : Factors c n z) (j : Factors c k w) : Factors c (n + k) (z * w) := by
  induction h with
  | nil => simpa using j
  | @cons n z g h ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc] using
      Factors.cons g ih

 theorem Factors.conj {c z : G} {n : ℕ} (h : Factors c n z) (g : G) :
    Factors c n (g * z * g⁻¹) := by
  induction h with
  | nil => simpa using (Factors.nil : Factors c 0 1)
  | @cons n z q h ih =>
    have e : ((g*q)*c*(g*q)⁻¹)*(g*z*g⁻¹) = g*((q*c*q⁻¹)*z)*g⁻¹ := by simp [mul_assoc]
    rw [← e]
    exact Factors.cons (g*q) ih

 theorem self_factor (c : G) : Factors c 1 c := by
  simpa using (Factors.cons 1 (Factors.nil : Factors c 0 1))

 theorem comm_mul_left (x y z : G) :
    comm (x*y) z = (x * comm y z * x⁻¹) * comm x z := by
  unfold comm
  simp [mul_assoc]

 theorem comm_mul_right (x y z : G) :
    comm x (y*z) = comm x y * (y * comm x z * y⁻¹) := by
  unfold comm
  simp [mul_assoc]

/-- No finite-order hypothesis is needed for the positive rs construction. -/
 theorem powers (x y : G) (r s : ℕ) :
    Factors (comm x y) (r*s) (comm (x^r) (y^s)) := by
  have single (s : ℕ) : Factors (comm x y) s (comm x (y^s)) := by
    induction s with
    | zero => simpa [comm] using (Factors.nil : Factors (comm x y) 0 1)
    | succ s ih =>
      rw [pow_succ, comm_mul_right]
      simpa using ih.mul ((self_factor (comm x y)).conj (y^s))
  induction r with
  | zero => simpa [comm] using (Factors.nil : Factors (comm x y) 0 1)
  | succ r ih =>
    rw [pow_succ, comm_mul_left]
    simpa [Nat.succ_mul, Nat.add_comm] using ((single s).conj (x^r)).mul ih

/-- A finite-order horizontal generator supplies m positive factors for 1. -/
 theorem identity_block (x y : G) (m : ℕ) (hx : x^m = 1) :
    Factors (comm x y) m 1 := by
  simpa [hx, comm] using powers x y m 1

 theorem identity_blocks (x y : G) (m q : ℕ) (hx : x^m = 1) :
    Factors (comm x y) (q*m) 1 := by
  induction q with
  | zero => simpa using (Factors.nil : Factors (comm x y) 0 1)
  | succ q ih =>
    simpa [Nat.succ_mul] using ih.mul (identity_block x y m hx)

/-- Append any number of positive identity blocks to an existing product. -/
 theorem pad {x y z : G} {n : ℕ} (h : Factors (comm x y) n z)
    (m q : ℕ) (hx : x^m = 1) : Factors (comm x y) (n+q*m) z := by
  simpa using h.mul (identity_blocks x y m q hx)

/-- Replace every positive factor by a positive one-factor decomposition. -/
 theorem Factors.replace {c d z : G} {n : ℕ}
    (h : Factors d n z) (hd : Factors c 1 d) : Factors c n z := by
  induction h with
  | nil => exact Factors.nil
  | @cons n z g h ih =>
    simpa [Nat.add_comm] using (hd.conj g).mul ih

 theorem inverse_comm (x y : G) :
    comm x⁻¹ y⁻¹ = (x*y)⁻¹ * comm x y * ((x*y)⁻¹)⁻¹ := by
  simp [comm, mul_assoc]

/-- Simultaneously negative exponents still give positive conjugates. -/
 theorem inverse_powers (x y : G) (r s : ℕ) :
    Factors (comm x y) (r*s) (comm ((x⁻¹)^r) ((y⁻¹)^s)) := by
  apply (powers x⁻¹ y⁻¹ r s).replace
  rw [inverse_comm]
  exact (self_factor (comm x y)).conj ((x*y)⁻¹)

/-- Finite order permits the complementary rectangle count. -/
 theorem complementary (x y : G) (m r s : ℕ)
    (hx : x^m = 1) (hy : y^m = 1) (hr : r ≤ m) (hs : s ≤ m) :
    Factors (comm x y) ((m-r)*(m-s)) (comm (x^r) (y^s)) := by
  have complement (z : G) (t : ℕ) (hz : z^m = 1) (ht : t ≤ m) :
      z^t = (z⁻¹)^(m-t) := by
    have h : z^(m-t) * z^t = 1 := by
      rw [← pow_add, Nat.sub_add_cancel ht, hz]
    simpa using eq_inv_of_mul_eq_one_right h
  rw [complement x r hx hr, complement y s hy hs]
  exact inverse_powers x y (m-r) (m-s)

end PositiveBoundary
