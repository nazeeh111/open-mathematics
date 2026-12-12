import ArrayLifting
import Mathlib.Algebra.Polynomial.Div

/-! The graph lemma. Specializing the height variable to one gives a
univariate pair. A second, odd-size partition gives the Bézout relation
below. Propagating the specialization to powers of (X - 1) determines
the heights, even though the graph itself can have even cardinality. -/
namespace GraphSymmetry
open Polynomial
set_option maxHeartbeats 1200000

variable {F : Type*} [Field F]

/-- The coprimality needed after projection, in polynomial form. At a
length m the two relations use the interval J and its two color classes
A and J-A, and n=m-1. -/
theorem projection_coprime (n : ℕ) (J A L R : F[X])
    (interval : (1-X)*J = 1-X^(n+1))
    (parts : A*L+(J-A)*R = X^n) : IsCoprime J A := by
  refine ⟨1-X+X*R,X*(L-R),?_⟩
  calc
    _ = (1-X)*J + X*(A*L+(J-A)*R) := by ring
    _ = 1 := by rw [interval,parts,pow_succ]; ring

private theorem infinitely_divisible (a : F[X])
    (h : ∀ n : ℕ, (X-C (1:F))^n ∣ a) : a=0 := by
  by_contra ne
  obtain ⟨b,hb⟩ := h (a.natDegree+1)
  have p : (X-C (1:F))^(a.natDegree+1) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have bn : b ≠ 0 := by intro e; rw [e,mul_zero] at hb; exact ne hb
  have d := congrArg natDegree hb
  rw [natDegree_mul p bn,natDegree_pow,natDegree_X_sub_C] at d
  omega

/-- Polynomial form of the graph argument. M,N are the support graph
and its reversal in the box [0,n] × [0,h]. The inner indeterminate
measures height. U and V represent one color and the reversed other
color. The zero relation is the reduced even norm in characteristic two. -/
theorem graph (n h : ℕ) (f : ℕ → ℕ) (M N U V : Polynomial (F[X]))
    (dM : M.natDegree ≤ n) (dN : N.natDegree ≤ n)
    (height : ∀ i, i≤n → f i ≤ h)
    (a : ∀ i, i≤n → M.coeff i = X^(f i))
    (b : ∀ i, i≤n → N.coeff i = X^(h-f (n-i)))
    (norm : M*V+N*U=0)
    (L R : F[X])
    (interval : (1-X)*(M.map (evalRingHom (1:F))) = 1-X^(n+1))
    (parts : (U.map (evalRingHom (1:F)))*L+
        (M.map (evalRingHom (1:F))-U.map (evalRingHom (1:F)))*R = X^n) :
    ∀ i, i≤n → f i + f (n-i) = f 0 + f n := by
  let ρ : F[X] →+* F := evalRingHom 1
  let p : F[X] := X-C 1
  have np : p ≠ 0 := X_sub_C_ne_zero _
  have ker (z : F[X]) : ρ z=0 ↔ p ∣ z := by
    change eval (1:F) z = 0 ↔ X-C (1:F) ∣ z
    exact (dvd_iff_isRoot).symm
  have cop : IsCoprime (M.map ρ) (U.map ρ) := projection_coprime n _ _ L R interval parts
  have one (i : ℕ) (e : i≤n) : (M.map ρ).coeff i ≠ 0 := by
    rw [coeff_map,a i e,map_pow]
    have y : ρ X = 1 := by change eval (1:F) X = 1; rw [eval_X]
    rw [y,one_pow]
    exact one_ne_zero
  have big := le_natDegree_of_ne_zero (one n le_rfl)
  intro i le
  have eq : M.coeff 0 * N.coeff i - N.coeff 0 * M.coeff i = 0 := by
    apply infinitely_divisible
    intro t
    have d := (ArrayLifting.proportional ρ p np ker M N V U (one 0 (Nat.zero_le _)) cop
      (dM.trans big) (dN.trans big) t (by rw [norm]; exact dvd_zero _)).2
    rw [← map_pow,C_dvd_iff_dvd_coeff] at d
    have q := d i
    rw [coeff_sub,coeff_C_mul,coeff_C_mul] at q
    exact q
  rw [sub_eq_zero,a _ (Nat.zero_le _),b _ le,b _ (Nat.zero_le _),a _ le,
    Nat.sub_zero,← pow_add,← pow_add] at eq
  have e := congrArg natDegree eq
  rw [natDegree_X_pow,natDegree_X_pow] at e
  have u := height n le_rfl
  have v := height (n-i) (by omega)
  omega

#print axioms projection_coprime
#print axioms graph
end GraphSymmetry
