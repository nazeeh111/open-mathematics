import Transpose
import Mathlib.Algebra.CharP.Lemmas

/-!
# Detecting zero in a truncated polynomial ring

We use coefficient tests over a field. The transfer lemma allows substitutions
which change the truncation exponent.
-/
noncomputable section
namespace AJT.WangYang
open MvPolynomial Finset

abbrev F := ZMod 5

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The exponent four at every coordinate of a finite type. -/
def fours (I : Type) [Fintype I] : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 4)

@[simp] lemma fours_apply {I : Type} [Fintype I] (i : I) : fours I i = 4 := rfl

variable {I J K : Type} [Field K] {k l : ℕ}

/-- All monomials in the support have an exponent at least k. -/
def Killed (k : ℕ) (P : MvPolynomial I K) :=
  ∀ e : I →₀ ℕ, (∀ i, e i < k) → coeff e P = 0

variable {P Q : MvPolynomial I K}

lemma Killed.add (hp : Killed k P) (hq : Killed k Q) : Killed k (P+Q) := by
  intro e he
  rw [coeff_add, hp _ he, hq _ he, add_zero]

lemma Killed.sub (hp : Killed k P) (hq : Killed k Q) : Killed k (P-Q) := by
  intro e he
  rw [coeff_sub, hp _ he, hq _ he, sub_zero]

lemma Killed.mul (hp : Killed k P) (R : MvPolynomial I K) : Killed k (P*R) := by
  classical
  intro e he
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨d,g⟩ h
  have hsum : d+g=e := mem_antidiagonal.mp h
  have hd : ∀ i, d i < k := by
    intro i
    have eq := DFunLike.congr_fun hsum i
    rw [Finsupp.add_apply] at eq
    have := he i
    omega
  change coeff d P * coeff g R = 0
  rw [hp d hd,zero_mul]

lemma killed_sum (s : Finset J) (T : J → MvPolynomial I K)
    (ht : ∀ j ∈ s, Killed k (T j)) : Killed k (∑ j ∈ s, T j) := by
  intro e he
  rw [coeff_sum]
  exact sum_eq_zero (fun j hj => ht j hj e he)

lemma killed_pow (i : I) (k : ℕ) : Killed k ((X i : MvPolynomial I K) ^ k) := by
  classical
  intro e he
  rw [X_pow_eq_monomial,coeff_monomial]
  split
  next h =>
    have e' := DFunLike.congr_fun h i
    simp only [Finsupp.single_eq_same] at e'
    have := he i
    omega
  rfl

lemma Killed.map (hp : Killed k P) (x : I → MvPolynomial J K)
    (hx : ∀ i, Killed l ((x i)^k)) : Killed l (aeval x P) := by
  classical
  rw [P.as_sum, map_sum]
  apply killed_sum
  intro t ht
  have ex : ∃ i, k ≤ t i := by
    by_contra! h
    exact mem_support_iff.mp ht (hp t h)
  obtain ⟨i,hi⟩ := ex
  have le : Finsupp.single i k ≤ t := Finsupp.single_le_iff.mpr hi
  have eq : monomial t (coeff t P) =
      X i ^ k * monomial (t - Finsupp.single i k) (coeff t P) := by
    rw [← monomial_single_add, add_tsub_cancel_of_le le]
  rw [eq,map_mul,map_pow,aeval_X]
  exact (hx i).mul _

variable [Fintype I]

lemma killed_linear [CharP K 5] (v : I → K) : Killed 5 (lin v ^ 5) := by
  have : CharP (MvPolynomial I K) 5 := by
    constructor
    intro n
    rw [← C_eq_coe_nat, ← C_0, C_inj, CharP.cast_eq_zero_iff K 5]
  rw [lin, sum_pow_char 5]
  apply killed_sum
  intro i _
  rw [mul_pow,mul_comm]
  exact (killed_pow i 5).mul _

def splitVar (j : J) : MvPolynomial (J × Fin 3) K :=
  ∑ a, X (j,a)

private lemma fourth (a b c : MvPolynomial J K)
    (ha : Killed 2 (a^2)) (hb : Killed 2 (b^2)) (hc : Killed 2 (c^2)) :
    Killed 2 ((a+b+c)^4) := by
  rw [show (a+b+c)^4 = a^2*(a^2+4*a*(b+c)+6*(b+c)^2) +
      b^2*(4*a*(b+3*c)+b^2+4*b*c+6*c^2) +
      c^2*(4*a*(3*b+c)+4*b*c+c^2) by ring]
  exact ((ha.mul _).add (hb.mul _)).add (hc.mul _)

lemma killed_split (j : J) : Killed 2 (splitVar (K:=K) j ^ 4) := by
  unfold splitVar
  rw [Fin.sum_univ_three]
  exact fourth _ _ _ (killed_pow _ 2) (killed_pow _ 2) (killed_pow _ 2)

lemma killed_drop (P : MvPolynomial I K)
    (hp : Killed 5 ((∏ i, X i)*P)) : Killed 4 P := by
  classical
  have mon : (∏ i, X i : MvPolynomial I K) = monomial (bits univ) 1 := by
    have hu : (bits (univ : Finset I)).support = univ := by
      ext i
      simp [Finsupp.mem_support_iff, bits_at]
    simpa only [hu, bits_at, mem_univ, if_true, pow_one] using
      (prod_X_pow_eq_monomial (s := bits (univ : Finset I)) (R := K))
  intro e he
  have h : ∀ i : I, (bits (univ : Finset I) + e : I →₀ ℕ) i < 5 := by
    intro i
    simp only [Finsupp.add_apply,bits_at,mem_univ,if_true]
    have := he i
    omega
  specialize hp _ h
  rw [mon,coeff_monomial_mul,one_mul] at hp
  exact hp

#print axioms Killed.map
#print axioms killed_drop
end AJT.WangYang
end
