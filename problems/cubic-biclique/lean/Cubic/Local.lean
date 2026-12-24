import Cubic.Bic
import Cubic.LocalCS

/-!
# The local biclique inequality

Finite-spin version of Sah, Sawhney, Stoner and Zhao, *A reverse Sidorenko
inequality*, Lemma 3.3 (arXiv:1809.09462v3). The recursive moments integrate
the spins at the root one at a time. This permits arbitrary degrees and
requires no symmetry or normalization of the interaction.
-/

noncomputable section
namespace Cubic
open Finset
variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {m n l : S → ℝ}

namespace Local

/-- Each of the k root copies tilts the common middle measure n.
The e middle vertices and c vertices on the far side are integrated
before taking the p-th power. -/
private noncomputable def moment (W : Matrix S S ℝ) (m l : S → ℝ) (e : ℕ) (p : ℝ) :
    ℕ → (S → ℝ) → ℕ → ℝ :=
  Nat.rec (motive := fun _ => (S → ℝ) → ℕ → ℝ)
    (fun n c => bic W n l e c ^ p)
    (fun _ M n c => ∑ x, m x * M (tilt W n x) c)

private theorem moment_zero (e : ℕ) (p : ℝ) (c : ℕ) :
    moment W m l e p 0 n c = bic W n l e c ^ p := rfl

private theorem moment_succ (e : ℕ) (p : ℝ) (k c : ℕ) :
    moment W m l e p (k + 1) n c = ∑ x, m x * moment W m l e p k (tilt W n x) c := rfl

private theorem moment_nn (hW : ∀ i j, 0 ≤ W i j)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hl : ∀ i, 0 ≤ l i)
    (e : ℕ) (p : ℝ) (k c : ℕ) : 0 ≤ moment W m l e p k n c := by
  induction k generalizing n with
  | zero => exact Real.rpow_nonneg (bic_nonneg hW hn hl e c) p
  | succ k ih =>
    exact sum_nonneg fun x _ => mul_nonneg (hm x) (ih (tilt_nonneg hW hn x))

/-- For the first two root spins use the mixed Cauchy–Schwarz inequality
on the space of e-tuples. Subsequent spins are averaged with ordinary
Cauchy–Schwarz. -/
private theorem log_convex (hW : ∀ i j, 0 ≤ W i j)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hl : ∀ i, 0 ≤ l i)
    (e : ℕ) {p : ℝ} (hp : 1 ≤ p) (k c : ℕ) :
    moment W m l e p (k + 1) n (c + 1) ^ 2 ≤
      moment W m l e p k n (c + 2) * moment W m l e p (k + 2) n c := by
  induction k generalizing n with
  | zero =>
    let g (y : Fin e → S) := ∑ z, l z * ∏ i, W (y i) z
    let w (y : Fin e → S) := (∏ i, n (y i)) * g y ^ c
    let h (x : S) (y : Fin e → S) := ∏ i, W x (y i)
    have hg y : 0 ≤ g y := sum_nonneg fun z _ =>
      mul_nonneg (hl z) (prod_nonneg fun i _ => hW _ _)
    have hw y : 0 ≤ w y :=
      mul_nonneg (prod_nonneg fun i _ => hn _) (pow_nonneg (hg y) _)
    have hh x y : 0 ≤ h x y := prod_nonneg fun i _ => hW _ _
    have h₀ : bic W n l e (c + 2) = ∑ y, w y * g y ^ 2 := by
      simp only [bic, w, g, pow_add, mul_assoc]
    have h₁ (x) : bic W (tilt W n x) l e (c + 1) = ∑ y, w y * h x y * g y := by
      refine sum_congr rfl fun y _ => ?_
      simp only [w, g, h, tilt, prod_mul_distrib, pow_succ]
      ac_rfl
    have h₂ (x z) : bic W (tilt W (tilt W n x) z) l e c =
        ∑ y, w y * h x y * h z y := by
      refine sum_congr rfl fun y _ => ?_
      simp only [w, g, h, tilt, prod_mul_distrib]
      ac_rfl
    simp only [moment_zero, moment_succ, h₀, h₁, h₂]
    exact mixed_cs hp hm hw hg hh
  | succ k ih =>
    exact sum_cs hm
      (fun x => moment_nn hW hm (tilt_nonneg hW hn x) hl e p (k + 1) (c + 1))
      (fun x => moment_nn hW hm (tilt_nonneg hW hn x) hl e p k (c + 2))
      (fun x => moment_nn hW hm (tilt_nonneg hW hn x) hl e p (k + 2) c)
      (fun x => ih (tilt_nonneg hW hn x))

/-- When the far side is empty, the middle sum separates into e factors.
Its p-th power then gives the r copies in the root biclique. -/
private theorem moment_right (hW : ∀ i j, 0 ≤ W i j) (hn : ∀ i, 0 ≤ n i)
    (m l : S → ℝ) {e : ℕ} (he : 1 ≤ e) (r k : ℕ) :
    moment W m l e ((r : ℝ) / e) k n 0 = bic W m n k r := by
  induction k generalizing n with
  | zero =>
    have hs : bic W n l e 0 = (∑ y, n y) ^ e := by
      simp only [bic, pow_zero, mul_one, Fintype.sum_pow]
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
    rw [moment_zero, hs, bic_zero_left, ← Real.rpow_natCast_mul (sum_nonneg fun y _ => hn y),
      mul_div_cancel₀ _ he', Real.rpow_natCast]
  | succ k ih =>
    rw [moment_succ, bic_succ_left]
    exact sum_congr rfl fun x _ => by rw [ih (tilt_nonneg hW hn x)]

/-- On each diagonal k + c = const, adjacent log-convexity implies the
interpolation bound one step from the left endpoint. Zero terms are allowed. -/
private theorem interpolate (M : ℕ → ℕ → ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (h : ∀ i j, M (i + 1) (j + 1) ^ 2 ≤ M i (j + 2) * M (i + 2) j)
    (k c : ℕ) :
    M (k + 1) c ^ (c + 1) ≤ M k (c + 1) ^ c * M (k + c + 1) 0 := by
  induction c generalizing k with
  | zero => simp
  | succ c ih =>
    rcases (hM (k + 1) (c + 1)).eq_or_lt with hz | hp
    · rw [← hz, zero_pow (Nat.succ_ne_zero _)]
      exact mul_nonneg (pow_nonneg (hM _ _) _) (hM _ _)
    refine le_of_mul_le_mul_right ?_ (pow_pos hp c)
    calc
      _ = (M (k + 1) (c + 1) ^ 2) ^ (c + 1) := by
        rw [← pow_add, ← pow_mul, show c.succ + 1 + c = 2 * (c + 1) by omega]
      _ ≤ (M k (c + 2) * M (k + 2) c) ^ (c + 1) :=
        pow_le_pow_left₀ (sq_nonneg _) (h k c) _
      _ = M k (c + 2) ^ (c + 1) * M (k + 2) c ^ (c + 1) := mul_pow ..
      _ ≤ M k (c + 2) ^ (c + 1) * (M (k + 1) (c + 1) ^ c * M (k + 1 + c + 1) 0) :=
        mul_le_mul_of_nonneg_left (ih (k + 1)) (pow_nonneg (hM _ _) _)
      _ = _ := by
        rw [show k + 1 + c + 1 = k + (c + 1) + 1 by omega,
          mul_comm (M (k + 1) (c + 1) ^ c), ← mul_assoc]

/-- Raising one edge cost to an integer multiple of its first degree
cancels that degree in the exponent. -/
private theorem cost_power (hW : ∀ i j, 0 ≤ W i j)
    (hn : ∀ i, 0 ≤ n i) (hl : ∀ i, 0 ≤ l i)
    {d e : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    cost W n l d e ^ (r * d) = bic W n l e d ^ ((r : ℝ) / e) := by
  rw [cost, ← Real.rpow_mul_natCast (bic_nonneg hW hn hl e d), Nat.cast_mul]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [div_mul_eq_mul_div₀, one_mul, mul_comm (d : ℝ), mul_div_mul_right _ _ hd']

private theorem endpoint_power (hW : ∀ i j, 0 ≤ W i j)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hl : ∀ i, 0 ≤ l i)
    {r d e c : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hc : c ≠ 0) :
    ((cost W n l d e * cost W m n r d ^ (1 / (c : ℝ))) ^ (r * c)) ^ d =
      (bic W n l e d ^ ((r : ℝ) / e)) ^ c * bic W m n d r := by
  have hB : 0 ≤ cost W m n r d := cost_nonneg hW hm hn r d
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  calc
    _ = (cost W n l d e ^ (r * d)) ^ c *
        ((cost W m n r d ^ (c : ℝ)⁻¹) ^ c) ^ (d * r) := by
      simp only [one_div, mul_pow, ← pow_mul]
      rw [show r * c * d = r * d * c by ac_rfl,
        show c * (d * r) = r * d * c by ac_rfl]
    _ = _ := by
      rw [Real.rpow_inv_natCast_pow hB hc, cost_power hW hn hl hd,
        cost_power hW hm hn hr, div_self hd', Real.rpow_one]

end Local

open Local

/-- The local estimate after deleting a root of degree r. The adjacent
vertex has degree d, and its other neighbour has degree e ≤ r. -/
theorem local_bound {r d e : ℕ}
    (hW : ∀ i j, 0 ≤ W i j)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hl : ∀ i, 0 ≤ l i)
    (hd : 2 ≤ d) (he : 1 ≤ e) (her : e ≤ r) :
    (∑ x, m x * cost W (tilt W n x) l (d - 1) e ^ (r * (d - 1))) ≤
      (cost W n l d e * cost W m n r d ^ (1 / ((d - 1 : ℕ) : ℝ))) ^ (r * (d - 1)) := by
  have hr := he.trans her
  have hd' : 1 ≤ d := by omega
  have hc : 1 ≤ d - 1 := by omega
  let p := (r : ℝ) / e
  have he' : 0 < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
  have hp : 1 ≤ p := (le_div_iff₀ he').2 (by simpa using (Nat.cast_le.mpr her : (e : ℝ) ≤ r))
  have hleft : (∑ x, m x * cost W (tilt W n x) l (d - 1) e ^ (r * (d - 1))) =
      moment W m l e p 1 n (d - 1) := by
    rw [moment_succ]
    exact sum_congr rfl fun x _ =>
      congrArg (m x * ·) (cost_power hW (tilt_nonneg hW hn x) hl hc r)
  rw [hleft]
  have hB : 0 ≤ cost W m n r d := cost_nonneg hW hm hn r d
  have hC : 0 ≤ cost W n l d e := cost_nonneg hW hn hl d e
  refine (pow_le_pow_iff_left₀ (moment_nn hW hm hn hl e p _ _)
    (pow_nonneg (mul_nonneg hC (Real.rpow_nonneg hB _)) _) (by omega : d ≠ 0)).mp ?_
  rw [endpoint_power (c := d - 1) hW hm hn hl hr hd' (by omega)]
  have h := interpolate (fun i j => moment W m l e p i n j)
    (moment_nn hW hm hn hl e p) (log_convex hW hm hn hl e hp) 0 (d - 1)
  simp only [zero_add, Nat.sub_add_cancel hd'] at h
  rw [moment_right hW hn m l he r d] at h
  exact h

end Cubic
