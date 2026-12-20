import Fold

/-! The three folded blocks. Distances to a reflected copy are expressed in
half-units. The aggregate identity holds even for coincident slopes. -/
namespace Balance.Phases
open Finset

def twiceFold (p x : ℤ) := min (2*x) (p - 2*x)

theorem two_ranks (p x y : ℤ) :
    2*|x-y| + |2*x+2*y-p| =
      p - twiceFold p x - twiceFold p y + |twiceFold p x - twiceFold p y| := by
  simp only [twiceFold, abs_eq_max_neg]
  omega

variable {X : Type*} [Fintype X]

def direct (u v : X → ℤ) := ∑ i, |u i - v i|
def reflected2 (p : ℤ) (u v : X → ℤ) := ∑ i, |2 * u i + 2 * v i - p|

theorem three_sum (m p : ℤ) (hp : p = 2*m+1) (hn : (Fintype.card X : ℤ) = m)
    {u v : X → ℤ} (hu : 2 * ∑ i, u i = m*(m+1))
    (hv : 2 * ∑ i, v i = m*(m+1))
    (d : Equiv.Perm X) (du : ∀ i, twiceFold p (u i) = u (d i))
    (dv : ∀ i, twiceFold p (v i) = v (d i)) :
    direct u v + reflected2 p u v = m^2 := by
  have key : 2 * direct u v + reflected2 p u v =
      m * p - ∑ i, u i - (∑ i, v i) + direct u v := by
    unfold direct reflected2
    rw [mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ i, (p - u (d i) - v (d i) + |u (d i) - v (d i)|) := by
        exact sum_congr rfl fun i _ => by rw [two_ranks, du, dv]
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const,
          card_univ, nsmul_eq_mul, hn, Equiv.sum_comp d u, Equiv.sum_comp d v,
          Equiv.sum_comp d (fun i => |u i - v i|)]
  rw [hp] at key ⊢
  linarith

/-- An aggregate computation for distinct slopes on the folded group.
The four moment hypotheses are obtained by reindexing the same grid. -/
theorem distinct_slopes (p : ℤ) (hp : 0 < p) (m : ℤ) (u v : X → ℤ)
    (h₁ : 3 * ∑ i, Fold.Q p (u i + v i) = p*m*(m+1))
    (h₂ : 3 * ∑ i, Fold.Q p (u i - v i) = p*m*(m+1))
    (h₃ : 3 * ∑ i, Fold.Q p (2*u i) = p*m*(m+1))
    (h₄ : 3 * ∑ i, Fold.Q p (2*v i) = p*m*(m+1)) :
    3 * direct (fun i => Fold.radius p (u i)) (fun i => Fold.radius p (v i)) =
      m * (m+1) := by
  have e : 2*p * direct (fun i => Fold.radius p (u i)) (fun i => Fold.radius p (v i)) =
      2*(∑ i, Fold.Q p (u i + v i)) + 2*(∑ i, Fold.Q p (u i - v i)) -
        (∑ i, Fold.Q p (2 * u i)) - ∑ i, Fold.Q p (2 * v i) := by
    unfold direct
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => Fold.distance hp _ _
  apply mul_left_cancel₀ (show p ≠ 0 by omega)
  linarith

theorem mixed_order (m a b c l r : ℤ) (hab : a = b) (hac : a = c)
    (hl : b + l = m^2) (hr : c + r = m^2) :
    2*(3*a) + 3*l + 3*r = 6*m^2 := by
  omega

private lemma sums (m : ℕ) :
    2 * (∑ i ∈ range m, ((i : ℤ)+1)) = m*((m : ℤ)+1) ∧
    6 * (∑ i ∈ range m, ((i : ℤ)+1)^2) = m*((m : ℤ)+1)*(2*m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [sum_range_succ, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2]

theorem folded_moment (m : ℕ) :
    3 * (∑ i ∈ range m, Fold.Q (2*m+1) ((i : ℤ)+1)) =
      (2*(m : ℤ)+1)*m*(m+1) := by
  have h : (∑ i ∈ range m, Fold.Q (2*m+1) ((i : ℤ)+1)) =
      (2*(m : ℤ)+1) * (∑ i ∈ range m, ((i : ℤ)+1)) -
      ∑ i ∈ range m, ((i : ℤ)+1)^2 := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [Fold.q_closed (by omega) (by omega)]
    ring
  rw [h]
  nlinarith [(sums m).1,(sums m).2,
    congrArg (fun z : ℤ => (2*m+1)*z) (sums m).1]

end Balance.Phases
