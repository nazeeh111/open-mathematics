import Std

namespace PerlesField

/-- Algebraic consequence of the two equations over any commutative ring.
The standard ring laws used by the proof are listed explicitly. -/
theorem normalized_equations {K : Type} [Mul K] [Add K] [Sub K] [OfNat K 1]
    (comm : ∀ a b : K, a*b = b*a)
    (dist : ∀ a b c : K, a*(b-c) = a*b - a*c)
    (unit : ∀ a : K, a*1 = a)
    (solve : ∀ a b c : K, a-b = c → a = b+c)
    (cancel : ∀ a b c : K, a+c = b+c → a = b)
    (x w : K) (first : x*(w-1) = 1) (second : w*(x-1) = 1) :
    x = w ∧ x*x = x+1 := by
  rw [dist, unit] at first second
  have hx := solve _ _ _ first
  have hw := solve _ _ _ second
  rw [comm w x] at hw
  have eq := cancel x w 1 (hx.symm.trans hw)
  exact ⟨eq, eq ▸ hx⟩

/-- The binary quadratic form has no nonzero zero modulo two. -/
theorem even_coordinates (p q : Int) (h : p*p = p*q + q*q) :
    p % 2 = 0 ∧ q % 2 = 0 := by
  have hmod := congrArg (fun z : Int => z % 2) h
  change (p*p) % 2 = (p*q + q*q) % 2 at hmod
  rw [Int.add_emod, Int.mul_emod, Int.mul_emod p q, Int.mul_emod q q] at hmod
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hp with hp|hp <;> rcases hq with hq|hq <;> simp_all

/-- No fraction p/q with integer p and positive denominator q solves
x² = x + 1. No reduced-fraction assumption is needed. -/
theorem no_fraction_root (q : Nat) : ∀ p : Int, 0 < q →
    p*p ≠ p*(q : Int) + (q : Int)*(q : Int) := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro p hpos h
    obtain ⟨hp,hq⟩ := even_coordinates p q h
    let a := p / 2
    let b := q / 2
    have pa : p = 2*a := by dsimp [a]; omega
    have qb : (q : Int) = 2*(b : Int) := by dsimp [b]; omega
    have hb : 0 < b := by omega
    have hlt : b < q := by omega
    rw [pa,qb] at h
    have small : a*a = a*(b : Int) + (b : Int)*(b : Int) := by
      have norm (u v : Int) : (2*u)*(2*v) = 4*(u*v) := by
        calc
          (2*u)*(2*v) = (2*2)*(u*v) := by ac_rfl
          _ = _ := rfl
      simp only [norm] at h
      omega
    exact ih b hlt a hb small

/-- Integer representatives of x=p/q and w=r/s. Cross multiplication of
x(w-1)=1 and w(x-1)=1 forces x=w and x²=x+1. -/
theorem normalized_fraction_equations (p q r s : Int) (hs : 0 < s)
    (first : p*(r-s) = q*s) (second : r*(p-q) = q*s) :
    p*s = r*q ∧ p*p = p*q + q*q := by
  rw [Int.mul_sub] at first second
  rw [Int.mul_comm r p] at second
  have eq : p*s = r*q := by omega
  refine ⟨eq, ?_⟩
  have prod : p*r = p*s + q*s := by omega
  have scale : (p*p)*s = (p*q + q*q)*s := by
    calc
      (p*p)*s = p*(p*s) := by ac_rfl
      _ = p*(r*q) := by rw [eq]
      _ = (p*r)*q := by ac_rfl
      _ = (p*s + q*s)*q := by rw [prod]
      _ = (p*q + q*q)*s := by
        simp only [Int.add_mul]
        ac_rfl
  exact Int.eq_of_mul_eq_mul_right (by omega) scale

theorem no_rational_normalization (p r : Int) (q s : Nat)
    (hq : 0 < q) (hs : 0 < s)
    (first : p*(r-(s : Int)) = (q : Int)*s)
    (second : r*(p-(q : Int)) = (q : Int)*s) : False := by
  have paired := normalized_fraction_equations p q r s (by omega) first second
  exact no_fraction_root q p hq paired.2

#print axioms normalized_equations
#print axioms even_coordinates
#print axioms no_fraction_root
#print axioms normalized_fraction_equations
#print axioms no_rational_normalization

end PerlesField
