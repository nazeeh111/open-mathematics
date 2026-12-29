import CentralLift

/-!
Central error equations can be checked over the binary field even when
an error itself is not an involution. At exponent bound 2^(m+1), the
2^m powers form a central elementary abelian group. A spanning set of
binary equations lowers the exponent bound by one.
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

theorem center_one : G.Central G.one := fun _ => (G.oneMul _).trans (G.mulOne _).symm

theorem center_mul {x y : A} (hx : G.Central x) (hy : G.Central y) : G.Central (x*y) :=
  fun z => (G.commutes_mul (hx z).symm (hy z).symm).symm

theorem center_inv {x : A} (hx : G.Central x) : G.Central (G.inv x) :=
  fun z => (G.commutes_inv (hx z).symm).symm

theorem center_pow {x : A} (hx : G.Central x) (m : Nat) : G.Central (G.iterateSquare m x) := by
  induction m generalizing x with
  | zero => exact hx
  | succ m ih => exact ih (G.center_mul hx hx)

theorem iter_zero (m : Nat) : G.iterateSquare m G.one = G.one := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterateSquare, square, G.oneMul, ih]

theorem iter_succ (m : Nat) (x : A) :
    G.iterateSquare (m+1) x = square G.mul (G.iterateSquare m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => exact ih (square G.mul x)

theorem iter_mul (m : Nat) {x y : A} (h : G.Commutes x y) :
    G.iterateSquare m (x*y) = G.iterateSquare m x * G.iterateSquare m y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    rw [iterateSquare, iterateSquare, iterateSquare, G.square_mul_of_commutes h]
    exact ih (G.commutes_mul (G.commutes_mul h.symm h.symm).symm
      (G.commutes_mul h.symm h.symm).symm)

structure Linear where
  φ : Nat → A
  zero : φ 0 = G.one
  add : ∀ x y, φ (x ^^^ y) = φ x * φ y
  central : ∀ x, G.Central (φ x)

def combine (z : Nat → A) (x : Nat) : Nat → A
  | 0 => G.one
  | n+1 => (if x.testBit n then z n else G.one) * combine z x n

theorem combine_zero (z : Nat → A) (n : Nat) : G.combine z 0 n = G.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp [combine, G.oneMul, ih]

theorem combine_above (z : Nat → A) (n i : Nat) (h : n ≤ i) :
    G.combine z (2^i) n = G.one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [combine, Nat.testBit_two_pow_of_ne (by omega), if_neg (by decide), G.oneMul]
    exact ih (by omega)

theorem combine_unit (z : Nat → A) (n i : Nat) (h : i < n) :
    G.combine z (2^i) n = z i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i
      rw [combine, Nat.testBit_two_pow_self, if_pos rfl, G.combine_above _ _ _ (Nat.le_refl _),
        G.mulOne]
    · rw [combine, Nat.testBit_two_pow_of_ne e, if_neg (by decide), G.oneMul]
      exact ih (by omega)

theorem combine_central {z : Nat → A} (hz : ∀ i, G.Central (z i)) (x n : Nat) :
    G.Central (G.combine z x n) := by
  induction n with
  | zero => exact G.center_one
  | succ n ih =>
    rw [combine]
    exact G.center_mul (by split; exact hz _; exact G.center_one) ih

theorem combine_add {z : Nat → A} (hz : ∀ i, G.Central (z i))
    (sq : ∀ i, square G.mul (z i) = G.one) (n x y : Nat) :
    G.combine z (x ^^^ y) n = G.combine z x n * G.combine z y n := by
  induction n with
  | zero => exact (G.oneMul _).symm
  | succ n ih =>
    rw [combine, combine, combine, Nat.testBit_xor, ih]
    have he : (if x.testBit n ^^ y.testBit n then z n else G.one) =
        (if x.testBit n then z n else G.one) * (if y.testBit n then z n else G.one) := by
      cases x.testBit n <;> cases y.testBit n <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, G.oneMul, G.mulOne,
          show z n * z n = G.one from sq n]
    rw [he]
    have hc : G.Central (if y.testBit n then z n else G.one) := by
      split
      · exact hz _
      · exact G.center_one
    rw [G.assoc, G.assoc, ← G.assoc (if y.testBit n then z n else G.one),
      show (if y.testBit n then z n else G.one) * G.combine z x n =
        G.combine z x n * (if y.testBit n then z n else G.one) from hc _, G.assoc]

def scaled (z : Nat → A) (n m : Nat) (hz : ∀ i, G.Central (z i))
    (h : ∀ i, G.iterateSquare (m+1) (z i) = G.one) : G.Linear where
  φ x := G.combine (fun i => G.iterateSquare m (z i)) x n
  zero := G.combine_zero _ _
  add := G.combine_add (fun i => G.center_pow (hz i) m)
    (fun i => (G.iter_succ m (z i)).symm.trans (h i)) n
  central := fun x => G.combine_central (fun i => G.center_pow (hz i) m) x n

theorem reduce_exponent {z : Nat → A} {n : Nat} (hz : ∀ i, G.Central (z i))
    (outside : ∀ i, n ≤ i → z i = G.one)
    (binary : ∀ m (L : G.Linear),
      (∀ i, L.φ (2^i) = G.iterateSquare m (z i)) → ∀ i, L.φ (2^i) = G.one)
    (k : Nat) (bound : ∀ i, G.iterateSquare k (z i) = G.one) : ∀ i, z i = G.one := by
  induction k with
  | zero => exact bound
  | succ k ih =>
    let L := G.scaled z n k hz bound
    have unit (i : Nat) : L.φ (2^i) = G.iterateSquare k (z i) := by
      change G.combine (fun j => G.iterateSquare k (z j)) (2^i) n = _
      by_cases h : i < n
      · exact G.combine_unit _ n i h
      · rw [G.combine_above _ n i (by omega), outside i (by omega), G.iter_zero]
    exact ih (fun i => (unit i).symm.trans (binary k L unit i))

end UniversalInvolutionGroup.GroupLaws
