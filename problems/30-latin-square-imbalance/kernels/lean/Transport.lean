import JointGrid

/-!
# Two changes of frequency on the folded grid

The weights can be in any commutative ring. The scaled grid phase is
kept integral until the last step.
-/
namespace Balance.Kernels
open Finset Fold

variable {V G R : Type*} [Fintype V] [Fintype G] [CommRing R]

theorem twice_phase {s : ℤ} (hs : 0 < s) (j d v v' : ℤ)
    (hv : v' ≡ -2*v [ZMOD s]) :
    Q (3*s) (2*(j*s+3*d*v)) = Q (3*s) (j*s+3*d*v') := by
  rw [← q_neg (by omega : 0 < 3*s) (2*(j*s+3*d*v))]
  apply q_congr
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hv
  exact ⟨j-d*k, by linear_combination -3*d*hk⟩

theorem reindex_weight (e : Equiv.Perm V) (f w : V → R) :
    ∑ v, w v * f (e v) = ∑ v, w (e.symm v) * f v := by
  simpa using Equiv.sum_comp e (fun v => w (e.symm v) * f v)

theorem equalize (e : Equiv.Perm V) (p a b f : V → R) (q : R)
    (h : ∀ v, a v = q - p v - b (e.symm v)) :
    ∑ v, ((p v + a v)*f v + b v*f (e v)) = q * ∑ v, f v := by
  rw [sum_add_distrib, reindex_weight, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro v _
  rw [h]
  ring

theorem two_sums (e : G → Equiv.Perm V) (g u : V → R)
    (h₁ : ∑ v, u v = ∑ v, g v)
    (h₂ : ∀ v, ∑ i, g (e i v) = Fintype.card G • u v) :
    (∀ i, ∑ v, (g (e i v) - u v) = 0) ∧
    (∀ v, ∑ i, (g (e i v) - u v) = 0) := by
  constructor
  · intro i
    rw [sum_sub_distrib, Equiv.sum_comp (e i), h₁, sub_self]
  · intro v
    rw [sum_sub_distrib, h₂, sum_const, card_univ, sub_self]

theorem one_sums (e : G → Equiv.Perm V) (p : V → R) (q : R) (b : G → V → R)
    (total : ∑ v, (q - p v) = 0)
    (hr : ∀ i, ∑ v, b i v = 0)
    (hc : ∀ v, ∑ i, b i ((e i).symm v) = Fintype.card G • (q - p v)) :
    (∀ i, ∑ v, (q - p v - b i ((e i).symm v)) = 0) ∧
    (∀ v, ∑ i, (q - p v - b i ((e i).symm v)) = 0) := by
  constructor
  · intro i
    rw [sum_sub_distrib, total, (e i).symm.sum_comp, hr, sub_self]
  · intro v
    rw [sum_sub_distrib, hc, sum_const, card_univ, sub_self]

theorem transport_grid (e : Equiv.Perm V) (p a b : V → R) (q : R)
    (s d j : ℤ) (hs : 0 < s) (u : V → ℤ)
    (hv : ∀ v, u (e v) ≡ -2*u v [ZMOD s])
    (h : ∀ v, a v = q - p v - b (e.symm v)) :
    ∑ v, ((p v+a v)*(Q (3*s) (j*s+3*d*u v) : R) +
      b v*(Q (3*s) (2*(j*s+3*d*u v)) : R)) =
      q * ∑ v, (Q (3*s) (j*s+3*d*u v) : R) := by
  rw [← equalize e p a b (fun v => (Q (3*s) (j*s+3*d*u v) : R)) q h]
  apply sum_congr rfl
  intro v _
  simp only [twice_phase hs j d _ _ (hv v)]

end Balance.Kernels
