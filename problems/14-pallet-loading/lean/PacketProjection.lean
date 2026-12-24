import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The integer map in the column projection. Its jumps supply the added
length-b intervals. The charge pays for every positive excess in one sample. -/
namespace PalletLoading.PacketProjection
open Finset

structure Params where
  a : ℤ
  b : ℤ
  lam : ℤ
  k : ℤ
  mu : ℤ
  pos : 0 < a
  long : 0 < b
  levels : 0 < k
  small : 0 ≤ mu
  first : mu < lam
  last : lam + mu < a
  room : k*a-lam+mu < b

namespace Params
variable (p : Params)

def F : ℤ := p.k*p.a-p.lam
def hit (u : ℤ) : Prop :=
  ∃ j : ℤ, 1 ≤ j ∧ j ≤ p.k ∧ j*p.a ≤ u+p.lam ∧ u+p.lam ≤ j*p.a+p.mu

open Classical in
noncomputable def bit (u : ℤ) : ℤ := if p.hit u then 1 else 0
noncomputable def y (t : ℤ) : ℤ := t/p.b - p.bit (t%p.b)
noncomputable def project (h t : ℤ) : ℤ := h-p.y t
def step (u : ℤ) : ℤ := min p.k ((u+p.lam)/p.a)
def charge (t : ℤ) : ℤ := p.k*(t/p.b)+p.step (t%p.b)
def arg (h t : ℤ) : ℤ := h*p.b-t

private theorem bit_bounds (u : ℤ) : 0 ≤ p.bit u ∧ p.bit u ≤ 1 := by
  unfold bit
  split <;> omega

private theorem rolls (u v : ℤ) (hu : p.hit u) (hv : 0 ≤ v)
    (ord : v ≤ u) (d : p.a ∣ u-v) : p.hit v := by
  obtain ⟨j, hj, jk, h0, h1⟩ := hu
  obtain ⟨m, hm⟩ := d
  have hm0 : 0 ≤ m := by
    by_contra! h
    have hh := mul_neg_of_pos_of_neg p.pos h
    omega
  have eq : (j-m)*p.a = j*p.a-(u-v) := by rw [hm]; ring
  refine ⟨j-m, ?_, by omega, by omega, by omega⟩
  by_contra! h
  have hh := mul_nonpos_of_nonpos_of_nonneg (show j-m ≤ 0 by omega) p.pos.le
  have := p.first
  omega

private theorem form (h t : ℤ) :
    p.arg h t = (h-t/p.b)*p.b-t%p.b := by
  unfold arg
  have he := (Int.ediv_emod_unique (a := t) (q := t/p.b) (r := t%p.b)
    p.long).mp ⟨rfl, rfl⟩
  linear_combination he.1

theorem monotone {h t h' t' : ℤ}
    (ord : p.arg h t ≤ p.arg h' t')
    (d : p.a ∣ p.arg h' t'-p.arg h t) :
    p.project h t ≤ p.project h' t' := by
  rw [p.form, p.form] at ord d
  have r := Int.emod_lt_of_pos t p.long
  have r' := Int.emod_nonneg t' p.long.ne'
  have inc : h-t/p.b ≤ h'-t'/p.b := by
    by_contra! hgt
    have lt := mul_le_mul_of_nonneg_right (show h'-t'/p.b+1 ≤ h-t/p.b by omega)
      p.long.le
    rw [add_mul, one_mul] at lt
    omega
  unfold project y
  rcases inc.eq_or_lt with e|e
  · rw [e] at ord d
    have eq : p.a ∣ t%p.b-t'%p.b := by
      convert d using 1
      ring
    have roll : p.hit (t%p.b) → p.hit (t'%p.b) :=
      fun hx => p.rolls _ _ hx r' (by omega) eq
    by_cases ht : p.hit (t%p.b)
    · simp only [bit, if_pos ht, if_pos (roll ht)]
      omega
    · have := p.bit_bounds (t'%p.b)
      rw [show p.bit (t%p.b) = 0 by simp [bit, ht]]
      omega
  · have hb := p.bit_bounds (t%p.b)
    have := p.bit_bounds (t'%p.b)
    omega

private theorem small_end {u : ℤ} (hu : 0 ≤ u) (hu' : u ≤ p.mu) :
    p.bit u = 0 ∧ p.step u = 0 := by
  have hl := p.first
  have hm := p.small
  have h0 : u+p.lam < p.a := by have := p.last; omega
  have hn : ¬p.hit u := by
    rintro ⟨j, hj, _, t, _⟩
    have hh := mul_le_mul_of_nonneg_right hj p.pos.le
    rw [one_mul] at hh
    omega
  have hq : (u+p.lam)/p.a = 0 :=
    ((Int.ediv_emod_unique (a := u+p.lam) (r := u+p.lam) p.pos).mpr
      ⟨by ring, by omega, h0⟩).1
  have := p.levels
  simp [bit, hn, step, hq, min_eq_right (show (0:ℤ) ≤ p.k by omega)]

private theorem large_end {u : ℤ} (hu : 0 ≤ u) (hu' : u ≤ p.mu) :
    p.bit (p.F+u) = 1 ∧ p.step (p.F+u) = p.k := by
  have h : p.hit (p.F+u) := by
    have := p.levels
    unfold F
    exact ⟨p.k, by omega, le_rfl, by omega, by omega⟩
  have he : p.k ≤ (p.F+u+p.lam)/p.a := by
    apply (Int.le_ediv_iff_mul_le p.pos).mpr
    unfold F
    omega
  simp [bit, h, step, min_eq_left he]

private theorem divrem {v w : ℤ} (lo : 0 ≤ w) (hi : w < p.b) :
    (v*p.b+w)/p.b = v ∧ (v*p.b+w)%p.b = w := by
  apply (Int.ediv_emod_unique p.long).mpr
  exact ⟨by ring, lo, hi⟩

theorem endpoints {u : ℤ} (hu : 0 ≤ u) (hu' : u ≤ p.mu) (v : ℤ) :
    (p.y (v*p.b+u) = v ∧ p.charge (v*p.b+u) = p.k*v) ∧
    (p.y ((v+1)*p.b+(p.F+u)) = v ∧
     p.charge ((v+1)*p.b+(p.F+u)) = p.k*(v+2)) := by
  have hl : 0 ≤ p.F := by
    have h0 := mul_le_mul_of_nonneg_right (show 1 ≤ p.k from p.levels) p.pos.le
    rw [one_mul] at h0
    have := p.last
    unfold F
    omega
  have hr : p.F+p.mu < p.b := p.room
  obtain ⟨y0, c0⟩ := p.small_end hu hu'
  obtain ⟨y1, c1⟩ := p.large_end hu hu'
  obtain ⟨q0, m0⟩ := p.divrem (v := v) hu (by omega)
  obtain ⟨q1, m1⟩ := p.divrem (v := v+1) (w := p.F+u) (by omega) (by omega)
  simp only [y, charge, q0, q1, m0, m1, y0, y1, c0, c1]
  constructor <;> constructor <;> ring

theorem marker (h : ℤ) {u : ℤ} (lo : 0 ≤ u) (hi : u ≤ p.mu) :
    p.project h u = h ∧ p.project h (u + (p.b+p.F)) = h := by
  obtain ⟨⟨h0, _⟩, h1, _⟩ := p.endpoints lo hi 0
  rw [zero_mul, zero_add] at h0
  rw [zero_add, one_mul] at h1
  unfold project
  rw [show u+(p.b+p.F) = p.b+(p.F+u) by ring, h0, h1, sub_zero]
  exact ⟨rfl, rfl⟩

private theorem low (u : ℤ) (hu : 0 ≤ u) : 0 ≤ p.step u := by
  have := p.small
  have := p.first
  exact le_min p.levels.le ((Int.le_ediv_iff_mul_le p.pos).mpr (by rw [zero_mul]; omega))

private theorem enter {u v : ℤ} (huv : u ≤ v)
    (h0 : ¬p.hit u) (h1 : p.hit v) : p.step u < p.step v := by
  obtain ⟨j, hj, jk, jv, vj⟩ := h1
  have h : u+p.lam < j*p.a := by
    by_contra! hj'
    exact h0 ⟨j, hj, jk, hj', by omega⟩
  have hleft := (Int.ediv_lt_iff_lt_mul p.pos).mpr h
  have hright := (Int.le_ediv_iff_mul_le p.pos).mpr jv
  unfold step
  omega

theorem pay {t t' : ℤ} (h : t ≤ t') :
    p.charge t + max 0 (p.y t - p.y t') ≤ p.charge t' := by
  have dd := Int.ediv_le_ediv p.long h
  have h0 := p.bit_bounds (t%p.b)
  have h1 := p.bit_bounds (t'%p.b)
  unfold charge y
  rcases dd.eq_or_lt with eq|lt
  · have m (s : ℤ) := ((Int.ediv_emod_unique (a := s) (q := s/p.b) (r := s%p.b)
      p.long).mp ⟨rfl, rfl⟩).1
    have hu := m t
    rw [eq] at hu
    have hv := m t'
    have he : t%p.b ≤ t'%p.b := by omega
    have hh : p.step (t%p.b) ≤ p.step (t'%p.b) :=
      min_le_min le_rfl (Int.ediv_le_ediv p.pos (by omega))
    rw [eq]
    by_cases hb : p.bit (t%p.b) < p.bit (t'%p.b)
    · have h0' : ¬p.hit (t%p.b) := by
        intro hy
        rw [show p.bit (t%p.b) = 1 by simp [bit, hy]] at hb
        omega
      have h1' : p.hit (t'%p.b) := by
        by_contra hy
        rw [show p.bit (t'%p.b) = 0 by simp [bit, hy]] at hb
        omega
      have := p.enter he h0' h1'
      omega
    · omega
  · have he := mul_le_mul_of_nonneg_left (show t/p.b+1 ≤ t'/p.b by omega) p.levels.le
    rw [mul_add, mul_one] at he
    have hl := p.low _ (Int.emod_nonneg t' p.long.ne')
    have hh : p.step (t%p.b) ≤ p.k := min_le_left _ _
    omega

theorem pressure (n : ℕ) (T : ℕ → ℤ) (inc : ∀ i < n, T i ≤ T (i+1)) :
    (∑ i ∈ range n, max 0 (p.y (T i)-p.y (T (i+1)))) ≤
      p.charge (T n) - p.charge (T 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := ih (fun i hi => inc i (by omega))
    have g := p.pay (inc n (by omega))
    omega

theorem reset {h t h' u : ℤ} (lo : 0 ≤ u) (hi : u ≤ p.mu)
    (ord : p.arg h t ≤ p.arg h' u) (d : p.a ∣ p.arg h' u-p.arg h t) :
    p.project h t ≤ p.project h' (u+(p.b+p.F)) := by
  have hm := p.marker h' lo hi
  have he := p.monotone ord d
  omega

end Params
end PalletLoading.PacketProjection

#print axioms PalletLoading.PacketProjection.Params.reset
#print axioms PalletLoading.PacketProjection.Params.pressure
