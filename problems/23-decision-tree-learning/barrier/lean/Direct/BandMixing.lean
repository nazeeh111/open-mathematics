import Direct.BandPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic

/-! A quantitative bound for the sum of independent, non-identical bits modulo an integer. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

namespace Mixing

variable {U : Type} [Fintype U]

structure Law (U : Type) [Fintype U] where
  mass : U → ℚ
  pos : ∀ x, 0 ≤ mass x
  norm : ∑ x, mass x = 1

def energy (p : Law U) : ℚ := ∑ x, (p.mass x)^2

def low (p : Law U) := ∀ x, (Fintype.card U : ℚ) * p.mass x ≤ 2

def jump (e : Equiv.Perm U) (p : Law U) :=
  ∑ x, (p.mass x - p.mass (e x))^2

def cycle (e : Equiv.Perm U) :=
  ∀ x y, ∃ n : ℕ, n < Fintype.card U ∧ (e^[n]) x = y

def spread (e : Equiv.Perm U) (t : ℚ) (ht : t ∈ Set.Icc (0:ℚ) 1) (p : Law U) :
    Law U where
  mass x := (1-t) * p.mass x + t * p.mass (e x)
  pos x := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (p.pos x))
    (mul_nonneg ht.1 (p.pos _))
  norm := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,Equiv.sum_comp e,p.norm]
    ring

theorem stable (e : Equiv.Perm U) (t : ℚ) (ht : t ∈ Set.Icc (0:ℚ) 1) (p : Law U)
    (h : low p) : low (spread e t ht p) := by
  intro x
  have a := mul_le_mul_of_nonneg_left (h x) (sub_nonneg.mpr ht.2)
  have b := mul_le_mul_of_nonneg_left (h (e x)) ht.1
  simp only [spread]
  linarith

theorem lost (e : Equiv.Perm U) (t : ℚ) (ht : t ∈ Set.Icc (0:ℚ) 1) (p : Law U) :
    energy (spread e t ht p) + t*(1-t)*jump e p = energy p := by
  have w := Equiv.sum_comp e (fun x => p.mass x ^ 2)
  unfold energy jump
  rw [mul_sum,← sum_add_distrib]
  calc
    _ = ∑ x, ((1-t)*(p.mass x)^2+t*(p.mass (e x))^2) := by
      apply sum_congr rfl
      intro x _
      simp only [spread]
      ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,w];ring

theorem unit_bound (p : Law U) : energy p ≤ 1 := by
  apply le_trans _ p.norm.le
  apply sum_le_sum
  intro x hx
  have b := (single_le_sum (f := p.mass) (fun y _ => p.pos y) hx).trans p.norm.le
  rw [pow_two]
  exact mul_le_of_le_one_right (p.pos x) b

theorem enough (e : Equiv.Perm U) (c : cycle e) (p : Law U) (h : ¬ low p) :
    1 ≤ (Fintype.card U : ℚ)^4 * jump e p := by
  let R : ℚ := Fintype.card U
  unfold low at h
  push_neg at h
  obtain ⟨x,hx⟩ := h
  have r : 0 < R := by unfold R; exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have small : ∃ y, R * p.mass y ≤ 1 := by
    apply Classical.byContradiction
    intro b
    push_neg at b
    have a := Finset.sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨x⟩) (fun i _ => b i)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,p.norm,mul_one] at a
    exact (lt_irrefl R) a
  obtain ⟨y,hy⟩ := small
  have far : ∃ z, 1 < R^2 * (p.mass z - p.mass (e z)) := by
    apply Classical.byContradiction
    intro step
    push_neg at step
    have path (i : ℕ) : R^2 * (p.mass x - p.mass ((e^[i]) x)) ≤ i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply',Nat.cast_succ]
        linarith [step ((e^[i]) x)]
    obtain ⟨k,hk,eq⟩ := c x y
    have pxy := path k
    rw [eq] at pxy
    have a : (k:ℚ) < R := by unfold R; exact_mod_cast hk
    change 2 < R * p.mass x at hx
    linarith [mul_lt_mul_of_pos_left hx r,mul_le_mul_of_nonneg_left hy r.le]
  obtain ⟨z,hz⟩ := far
  have b : (p.mass z - p.mass (e z))^2 ≤ jump e p :=
    single_le_sum (f := fun i => (p.mass i - p.mass (e i))^2)
      (fun _ _ => sq_nonneg _) (mem_univ z)
  have hl := mul_le_mul_of_nonneg_left b (show 0 ≤ R^4 by positivity)
  have hi := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1) hz.le 2
  change 1 ≤ R^4 * jump e p
  linarith

abbrev Coin := {t : ℚ // t ∈ Set.Icc (0:ℚ) 1}

def play (e : Equiv.Perm U) (p : Law U) : List Coin → Law U
  | [] => p
  | t :: l => play e (spread e t.val t.property p) l

def sumVar (l : List Coin) := (l.map fun t => t.val*(1-t.val)).sum

theorem persists (e : Equiv.Perm U) (p : Law U) (l : List Coin) (h : low p) :
    low (play e p l) := by
  induction l generalizing p with
  | nil => exact h
  | cons t l ih => exact ih _ (stable e t.val t.property p h)

theorem spent (e : Equiv.Perm U) (c : cycle e) (p : Law U) (l : List Coin)
    (h : ¬ low (play e p l)) :
    sumVar l ≤ (Fintype.card U : ℚ)^4 * energy p := by
  induction l generalizing p with
  | nil =>
    have q : 0 ≤ energy p := sum_nonneg fun _ _ => sq_nonneg _
    change 0 ≤ _
    positivity
  | cons t l ih =>
    have step := ih (spread e t.val t.property p) h
    have bad : ¬ low p := fun ok => h (persists e _ _ ok)
    have nonneg := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
    have pay := mul_le_mul_of_nonneg_left (enough e c p bad) nonneg
    have hx := congrArg (fun r : ℚ => (Fintype.card U : ℚ)^4 * r)
      (lost e t.val t.property p)
    have eq : sumVar (t::l) = t.val*(1-t.val)+sumVar l := by simp [sumVar]
    dsimp only at hx
    rw [eq]
    linarith only [step,pay,hx]

theorem dispersed (e : Equiv.Perm U) (c : cycle e) (p : Law U) (l : List Coin)
    (large : (Fintype.card U : ℚ)^4 < sumVar l) : low (play e p l) := by
  by_contra b
  exact (not_le.mpr large) ((spent e c p l b).trans
    (mul_le_of_le_one_right (by positivity) (unit_bound p)))

theorem modular (n : ℕ) [NeZero n] : cycle (Equiv.addRight (1 : ZMod n)) := by
  intro x y
  have h (k : ℕ) : (Equiv.addRight (1:ZMod n))^[k] x = x + k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      simp [add_assoc]
  refine ⟨(y-x).val,by simpa using (y-x).val_lt,?_⟩
  rw [h,ZMod.natCast_zmod_val]
  ring

end Mixing

end Direct.Band
