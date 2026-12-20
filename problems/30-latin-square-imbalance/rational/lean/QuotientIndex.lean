import Equality
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Image

/-!
Arithmetic behind the rational convolution in the paper.
An atom at the reduced rational u/j contributes at m/t through n
precisely when n u t = m j. All products below are exact natural numbers.
-/

namespace Balance.Inversion
open Finset

variable {m t u j n v k : ℕ}

theorem index_iff (hm : m.Coprime t) (hu : u.Coprime j)
    (ht : 0 < t) (hp : 0 < u) :
    n * u * t = m * j ↔
    ∃ v k : ℕ, m = u * v ∧ j = t * k ∧ n = v * k := by
  constructor
  · intro h
    have hj : t ∣ j := hm.symm.dvd_mul_left.mp (h ▸ dvd_mul_left t (n*u))
    have hv : u ∣ m := hu.dvd_mul_right.mp (by
      rw [← h]
      exact dvd_mul_of_dvd_left (dvd_mul_left u n) t)
    obtain ⟨v, hvm⟩ := hv
    obtain ⟨k, hkj⟩ := hj
    refine ⟨v,k,hvm,hkj,?_⟩
    apply Nat.eq_of_mul_eq_mul_right ht
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [hvm, hkj] at h
    calc
      _ = n * u * t := by ring
      _ = _ := h
      _ = _ := by ring
  · rintro ⟨v,k,rfl,rfl,rfl⟩
    ring

theorem primitive_iff (hm : m.Coprime t) (hmv : m = u * v) :
    u.Coprime (t*k) ↔ u.Coprime k := by
  have ht : u.Coprime t := hm.of_dvd_left ⟨v,hmv⟩
  rw [Nat.coprime_mul_iff_right, and_iff_right ht]

/-- The change of variables on the two indices, with no cutoff assumptions. -/
theorem reduced_index (hm : m.Coprime t) (hmv : m = u * v)
    (ht : 0 < t) (hp : 0 < u) :
    (u.Coprime j ∧ n * u * t = m * j) ↔
    ∃ k, u.Coprime k ∧ j = t*k ∧ n = v*k := by
  constructor
  · rintro ⟨hj,h⟩
    obtain ⟨w,k,hw,rfl,hk⟩ := (index_iff hm hj ht hp).mp h
    have heq : w = v := Nat.eq_of_mul_eq_mul_left hp (hw.symm.trans hmv)
    exact ⟨k,(primitive_iff hm hmv).mp hj,rfl,heq ▸ hk⟩
  · rintro ⟨k,hk,rfl,rfl⟩
    exact ⟨(primitive_iff hm hmv).mpr hk,by rw [hmv]; ring⟩

/-- Finite filtered reindexing, valid also with repeated prime factors. -/
theorem reindex (hm : m.Coprime t) (hmv : m = u * v)
    (ht : 0 < t) (hp : 0 < u) (F : Finset ℕ) (a : ℕ → ℕ → ℤ) :
    (∑ jk ∈ (F.image (fun k => (t*k, v*k))).filter
       (fun jk => u.Coprime jk.1 ∧ jk.2 * u * t = m * jk.1), a jk.1 jk.2) =
    ∑ k ∈ F.filter (fun k => u.Coprime k), a (t*k) (v*k) := by
  have hf : (F.image (fun k => (t*k, v*k))).filter
       (fun jk => u.Coprime jk.1 ∧ jk.2 * u * t = m * jk.1) =
       (F.filter (fun k => u.Coprime k)).image (fun k => (t*k, v*k)) := by
    ext z
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨k,hk,rfl⟩,hj,_⟩
      exact ⟨k,⟨hk,(primitive_iff hm hmv).mp hj⟩,rfl⟩
    · rintro ⟨k,⟨hk,hj⟩,rfl⟩
      exact ⟨⟨k,hk,rfl⟩,(reduced_index hm hmv ht hp).mpr ⟨k,hj,rfl,rfl⟩⟩
  rw [hf, sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ht (congrArg Prod.fst h)

/-- An input with a nontrivial reduced numerator a keeps a
nontrivial numerator after multiplication by u/j when (a,j)=1. -/
theorem no_unit_fraction {a b : ℕ} (hab : a.Coprime b) (haj : a.Coprime j)
    (ha : 1 < a) : a * u * t ≠ b * j := by
  intro he
  have had : a ∣ b * j := he ▸ dvd_mul_of_dvd_left (dvd_mul_right a u) t
  have hone : (b * j).gcd a = 1 := (hab.mul_right haj).symm
  rw [Nat.gcd_eq_right_iff_dvd.mpr had] at hone
  omega

end Balance.Inversion
