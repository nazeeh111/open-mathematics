import Balance
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic

/-!
# The triangular wave and its two translated grids

All quantities here are integral. A point u on a circle of circumference m
has radius min(u, m-u) in representatives. The circle is only a device for
assigning ranks. Once ranks are assigned we take ordinary differences.
-/

namespace Balance.Fold
open Finset

def radius (m u : ℤ) : ℤ := min (u % m) (m - u % m)
def Q (m u : ℤ) : ℤ := u % m * (m-u % m)

variable {m u v : ℤ}

lemma q_congr (h : u ≡ v [ZMOD m]) : Q m u = Q m v := by
  change u % m = v % m at h
  simp only [Q, h]

lemma r_congr (h : u ≡ v [ZMOD m]) : radius m u = radius m v := by
  change u % m = v % m at h
  simp only [radius, h]

lemma q_closed (h : 0 ≤ u) (ht : u ≤ m) : Q m u = u*(m-u) := by
  rcases ht.eq_or_lt with rfl|hlt
  · simp [Q]
  · simp [Q, Int.emod_eq_of_lt h hlt]

lemma q_neg (hm : 0 < m) (u : ℤ) : Q m (-u) = Q m u := by
  have h₀ := Int.emod_nonneg u hm.ne'
  have h₁ := Int.emod_lt_of_pos u hm
  have h : -u ≡ m - u % m [ZMOD m] := by
    have ht : (-u) ≡ 0-u [ZMOD m] := by simp
    exact ht.trans ((Int.modEq_zero_iff_dvd.mpr (dvd_refl m)).symm.sub (Int.mod_modEq u m).symm)
  rw [q_congr h, q_closed (by omega) (by omega)]
  unfold Q
  ring

lemma r_range (hm : 0 < m) (x : ℤ) : 0 ≤ radius m x ∧ 2*radius m x ≤ m := by
  have := Int.emod_nonneg x hm.ne'
  have := Int.emod_lt_of_pos x hm
  unfold radius
  omega

lemma r_signed (m x : ℤ) :
    x ≡ radius m x [ZMOD m] ∨ x ≡ -radius m x [ZMOD m] := by
  unfold radius
  rcases le_total (x % m) (m - x % m) with h|h
  · rw [min_eq_left h]
    exact .inl (Int.mod_modEq _ _).symm
  · rw [min_eq_right h, neg_sub]
    right
    have h₁ := (Int.mod_modEq x m).symm.sub (Int.modEq_zero_iff_dvd.mpr (dvd_refl m)).symm
    simpa using h₁

private def kernel (m u v : ℤ) :=
  2 * Q m (u+v) + 2 * Q m (u-v) - Q m (2*u) - Q m (2*v)

private lemma kernel_symm (hm : 0 < m) (u v : ℤ) :
    kernel m u v = kernel m v u := by
  unfold kernel
  rw [add_comm v u, ← q_neg hm (v-u), neg_sub]
  ring

private lemma kernel_right (hm : 0 < m) (u v : ℤ) :
    kernel m u v = kernel m u (radius m v) := by
  have h : u ≡ u [ZMOD m] := Int.ModEq.refl u
  unfold kernel
  rcases r_signed m v with e|e
  · rw [q_congr (h.add e), q_congr (h.sub e), q_congr (e.mul_left 2)]
  · rw [q_congr (h.add e), q_congr (h.sub e), q_congr (e.mul_left 2),
      ← sub_eq_add_neg, sub_neg_eq_add, mul_neg, q_neg hm]
    ring

private lemma kernel_ordered (hv : 0 ≤ v) (hu : 2*u ≤ m) (huv : v ≤ u) :
    kernel m u v = 2*m*(u-v) := by
  unfold kernel
  rw [q_closed (by omega : 0 ≤ u+v) (by omega),
      q_closed (by omega : 0 ≤ u-v) (by omega),
      q_closed (by omega : 0 ≤ 2*u) (by omega),
      q_closed (by omega : 0 ≤ 2*v) (by omega)]
  ring

/-- Integral form of the distance identity for a folded circle. -/
theorem distance (hm : 0 < m) (u v : ℤ) :
    2*m*|radius m u-radius m v| =
    2*Q m (u+v) + 2*Q m (u-v) - Q m (2*u) - Q m (2*v) := by
  change _ = kernel m u v
  rw [kernel_right hm u v, kernel_symm hm, kernel_right hm _ u]
  obtain ⟨hu,hu'⟩ := r_range hm u
  obtain ⟨hv,hv'⟩ := r_range hm v
  rcases le_total (radius m u) (radius m v) with h|h
  · rw [abs_sub_comm, abs_of_nonneg (by omega), kernel_ordered hu hv' h]
  · rw [abs_of_nonneg (by omega), kernel_symm hm, kernel_ordered hv hu' h]

section Grid

variable (p : ℕ)

private theorem moments (n : ℕ) :
    2*(∑ x ∈ range n, (x : ℤ)) = n*((n : ℤ)-1) ∧
    6*(∑ x ∈ range n, (x : ℤ)^2) = n*((n : ℤ)-1)*(2*n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith [ih.1, ih.2]

def grid (j : ℤ) : ℤ := ∑ x : Fin p, Q (4*p) (4*(x.val : ℤ)+j)

lemma grid_sum (j : ℤ) (h : 0 ≤ j) (ht : j ≤ 3) :
    3 * grid p j = 8*(p : ℤ)*((p : ℤ)^2-1)+3*p*(4*j-j^2) := by
  unfold grid
  rw [Fin.sum_univ_eq_sum_range (fun x => Q (4*p) (4*(x : ℤ)+j))]
  have e : ∀ x ∈ range p, Q (4*p) (4*(x : ℤ)+j) =
      (16*p-8*j)*(x : ℤ)-16*(x : ℤ)^2+(4*p*j-j^2) := by
    intro x hx
    have := mem_range.mp hx
    rw [q_closed (by omega) (by omega)]
    ring
  rw [sum_congr rfl e]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  obtain ⟨ha,hb⟩ := moments p
  linear_combination (24*p-12*j)*ha - 8*hb

def residue [NeZero p] (u : ℤ) : Fin p :=
  ⟨(u%p).toNat, by
    have := Int.emod_lt_of_pos u (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p) : (0:ℤ)<p)
    have hp := NeZero.ne p
    omega⟩

lemma residue_val [NeZero p] (u : ℤ) :
    ((residue p u).val : ℤ) = u%p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (NeZero.ne p)))

lemma residue_congr [NeZero p] (u : ℤ) :
    ((residue p u).val : ℤ) ≡ u [ZMOD (p : ℤ)] := by
  rw [residue_val]
  exact Int.mod_modEq _ _

def InvertibleSlope (a : ℤ) := ∃ l : ℤ, l*a ≡ 1 [ZMOD (p : ℤ)]

lemma affine_bij [NeZero p] {a : ℤ} (ha : InvertibleSlope p a) (b : ℤ) :
    Function.Bijective (fun i : Fin p => residue p (a*i.val+b)) := by
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  obtain ⟨l, hl⟩ := ha
  have ht : a*i.val+b ≡ a*j.val+b [ZMOD (p : ℤ)] := by
    refine (residue_congr p _).symm.trans ?_
    rw [show residue p (a*i.val+b) = residue p (a*j.val+b) from hij]
    exact residue_congr p _
  have hu := (ht.sub (Int.ModEq.refl b)).mul_left l
  simp only [add_sub_cancel_right, ← mul_assoc] at hu
  have hv := (hl.mul_right (i.val : ℤ)).symm.trans (hu.trans (hl.mul_right (j.val : ℤ)))
  simp only [one_mul] at hv
  have hi := i.isLt
  have hj := j.isLt
  change (i.val : ℤ) % p = (j.val : ℤ) % p at hv
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hv
  exact Fin.ext (by omega)

lemma grid_reindex [NeZero p] {a : ℤ} (ha : InvertibleSlope p a) (b j : ℤ) :
    (∑ x : Fin p, Q (4*p) (4*(a*(x.val : ℤ)+b)+j)) = grid p j := by
  refine Fintype.sum_bijective _ (affine_bij p ha b) _ _ ?_
  intro x
  dsimp
  apply q_congr
  have e := (residue_congr p (a*x.val+b)).symm
  rw [Int.modEq_iff_dvd] at e ⊢
  obtain ⟨z, hz⟩ := e
  exact ⟨z, by linear_combination 4*hz⟩

end Grid
end Balance.Fold
