import Direct.RepeatPivotBound

/-!
# Choosing the parameters for the poor-prefix mass

Write ε = p/q. The counting argument alone uses cylinder error at most
2^(-4D), so the choice 2^(-10D) also suffices. We keep the stronger
m+1 missing positions from the strict definition of a poor prefix.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Pivot

theorem leaf_scale {p q s A : ℕ} (pos : 0 < q) (unit : p ≤ q) (scale : 16*q*s ≤ p*A) :
    16*s ≤ A := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 16*q*s := by ring
    _ ≤ p*A := scale
    _ ≤ q*A := Nat.mul_le_mul_right _ unit
    _ = _ := Nat.mul_comm _ _

/-- N is the cube size and K the sample size. A and B stand for 2^D and
2^(m+1). Each of the four error terms costs at most ε/128. -/
theorem scale_mass {M N K e p q r s D A B : ℕ}
    (apos : 0 < A) (bpos : 0 < B) (kpos : 0 < K)
    (pos : 0 < q) (unit : p ≤ q) (scale : 16*q*s ≤ p*A)
    (small : B ≤ A) (miss : 128*q*r*D ≤ p*B) (bias : e*A^4 ≤ N*K)
    (bound : M*K*B*A^2 ≤
      (r*(N*D)*K + s*((A+B)*(s^2*e)))*A^2 + s*((s+s)*(N*K + e*A^2))*B) :
    32*q*M ≤ p*N := by
  have leaves := leaf_scale pos unit scale
  have few : s ≤ A := by omega
  have square : 256*q*s^2 ≤ p*A^2 := by
    calc
      _ = (16*q*s)*(16*s) := by ring
      _ ≤ (p*A)*A := Nat.mul_le_mul scale leaves
      _ = _ := by ring
  have inf : 128*q*(r*(N*D)*K) ≤ p*N*K*B := by
    calc
      _ = (128*q*r*D)*(N*K) := by ring
      _ ≤ (p*B)*(N*K) := Nat.mul_le_mul_right _ miss
      _ = _ := by ring
  have dev : 128*q*(s*((A+B)*(s^2*e))) ≤ p*N*K*B := by
    calc
      _ ≤ 128*q*(s*((A+A)*(s^2*e))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl small)))
      _ = (256*q*s^2)*(s*A*e) := by ring
      _ ≤ (p*A^2)*(A*A*e) := Nat.mul_le_mul square
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ few))
      _ = p*(e*A^4) := by ring
      _ ≤ p*(N*K) := Nat.mul_le_mul_left _ bias
      _ = p*N*K*1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ bpos
  have rare : e*A^2 ≤ N*K :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right apos (by decide : 2 ≤ 4))).trans bias
  have long : 128*q*(s*((s+s)*(N*K + e*A^2))) ≤ 2*(p*N*K*A^2) := by
    calc
      _ = (256*q*s^2)*(N*K + e*A^2) := by ring
      _ ≤ (p*A^2)*(N*K + N*K) := Nat.mul_le_mul square (Nat.add_le_add le_rfl rare)
      _ = _ := by ring
  have shared : 0 < 4*K*B*A^2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) kpos) bpos) (Nat.pow_pos apos)
  apply Nat.le_of_mul_le_mul_right _ shared
  calc
    _ = 128*q*(M*K*B*A^2) := by ring
    _ ≤ 128*q*((r*(N*D)*K + s*((A+B)*(s^2*e)))*A^2 +
        s*((s+s)*(N*K + e*A^2))*B) := Nat.mul_le_mul_left _ bound
    _ = (128*q*(r*(N*D)*K) + 128*q*(s*((A+B)*(s^2*e))))*A^2 +
        (128*q*(s*((s+s)*(N*K + e*A^2))))*B := by ring
    _ ≤ (p*N*K*B + p*N*K*B)*A^2 + 2*(p*N*K*A^2)*B :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add inf dev))
        (Nat.mul_le_mul_right _ long)
    _ = _ := by ring

/-- For a nonempty deterministic sample and m < D, the sum of the true
uniform pivotal masses of these poor prefixes is at most ε/32. The stated
family conditions count occurrences individually. -/
theorem poor_accuracy {I J V : Type} [DecidableEq I] [Fintype I] [Fintype J] [Nonempty J]
    {Q : J → Input I} {R : Bool → Finset (Finset I)} {m D r s e p q : ℕ}
    (pos : 0 < q) (unit : p ≤ q) (scale : 16*q*s ≤ p*2^D)
    (small : m < D) (miss : 64*q*r*D ≤ p*2^m)
    (acc : Accurate Q e) (bias : e*2^(4*D) ≤ Fintype.card (Input I)*Fintype.card J)
    (t : UniformBarrier.Tree I) (up : Monotone t.run) (size : t.leaves ≤ s)
    (cache : Cache Q R t.run) (prime : ∀ b T, T ∈ R b → PrimeRow t.run b T)
    {U : Finset V} {bit : V → I} {path : V → Finset I} {value : V → Input I}
    (nodes : U.card ≤ s) (short : ∀ v ∈ U, (path v).card ≤ D)
    (poor : ∀ v ∈ U, Poor (groups R (2*D)) (path v) (bit v) m)
    (read : ∀ i, (U.filter fun v => bit v = i).card ≤ r)
    (apart : ∀ v ∈ U, ∀ w ∈ U, bit v = bit w → v ≠ w →
      Disjoint (face (path v) (value v)) (face (path w) (value w))) :
    32*q*(∑ v ∈ U, (face (path v) (value v) ∩ pivots t.run (bit v)).card) ≤
      p * Fintype.card (Input I) := by
  have leaves := leaf_scale pos unit scale
  have cap : s ≤ 2^D := by omega
  have total := poor_bound acc t up cache prime size cap nodes short poor read apart
  have twice : 128*q*r*D ≤ p*2^(m+1) := by
    rw [pow_succ,← Nat.mul_assoc]
    exact (le_of_eq (by ring : 128*q*r*D = 64*q*r*D*2)).trans (Nat.mul_le_mul_right _ miss)
  rw [Nat.mul_comm 2 D,pow_mul] at total
  rw [Nat.mul_comm 4 D,pow_mul] at bias
  exact scale_mass (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) Fintype.card_pos
    pos unit scale (Nat.pow_le_pow_right (by decide) small) twice bias total

/-- In the capped case m = D the empty group suffices for every test
strictly above the truncation depth. -/
theorem no_poor_at_cap {I : Type} [DecidableEq I] {S : Finset I} {D : ℕ}
    (short : S.card < D) (R : Bool → Finset (Finset I)) (k : ℕ) (i : I) :
    ¬ Poor (groups R k) S i D := by
  intro poor
  have large := poor ∅ (mem_insert_self _ _)
  rw [sdiff_empty] at large
  exact (not_lt_of_ge ((card_insert_le i S).trans short)) large

end Direct.Repetition.Pivot
