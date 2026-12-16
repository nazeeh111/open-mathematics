import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-! A primitive reciprocal filter is already unique on its first d
equations, with no exception at primes of bad determinant reduction. -/
namespace PrefixBound
open Polynomial
set_option maxHeartbeats 1200000
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : ℕ} {A B W V : K[X]}

lemma refl_twice (f : K[X]) : reflect d (reflect d f)=f := by
  ext
  rw [coeff_reflect, coeff_reflect, revAt_invol]

lemma refl_size {R : Type*} [CommRing R] {f : R[X]} (hf : f.natDegree ≤ d) :
    (reflect d f).natDegree ≤ d := by
  rw [natDegree_le_iff_degree_le, degree_le_iff_coeff_zero]
  intro n hn
  rw [Nat.cast_lt] at hn
  rw [coeff_reflect, revAt, Function.Embedding.coeFn_mk, if_neg (not_le_of_gt hn),
    coeff_eq_zero_of_natDegree_lt (hf.trans_lt hn)]

lemma anti (two : (2:K)≠0) {f : K[X]} (hf : f.natDegree ≤ d+d)
    (ha : reflect (d+d) f = -f) (low : X^d ∣ f) : f=0 := by
  have zero := X_pow_dvd_iff.mp low
  ext i
  rw [coeff_zero]
  by_cases high : d+d < i
  · exact coeff_eq_zero_of_natDegree_lt (hf.trans_lt high)
  have h := congrArg (fun g : K[X] => g.coeff i) ha
  change (reflect (d+d) f).coeff i=(-f).coeff i at h
  rw [coeff_reflect, revAt_le (by omega), coeff_neg] at h
  rcases lt_trichotomy i d with hi|hi|hi
  · exact zero i hi
  · subst i
    rw [Nat.add_sub_cancel] at h
    have e : (2:K) * f.coeff d = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (mul_eq_zero.mp e).resolve_left two
  · rw [zero _ (by omega)] at h
    exact neg_eq_zero.mp h.symm

theorem unique_prefix (two : (2:K)≠0)
    (first : A.coeff 0=1) (w0 : W.coeff 0=1) (v0 : V.coeff 0=1)
    (wdeg : W.natDegree=d) (vdeg : V.natDegree≤d)
    (prim : IsCoprime W (reflect d W))
    (w : X^d ∣ A*reflect d W - B*W)
    (v : X^d ∣ A*reflect d V - B*V) : V=W := by
  have h : IsCoprime X A := by
    obtain ⟨f,hf⟩:=X_dvd_iff.mpr (show (1-A).coeff 0=0 by simp [first])
    exact ⟨f,1,by rw [mul_comm f,←hf];ring⟩
  have low : X^d ∣ reflect d W*V-reflect d V*W := by
    have power : IsCoprime (X^d) A := h.pow_left
    apply power.dvd_of_dvd_mul_left
    rw [show A*(reflect d W*V-reflect d V*W)=
      (A*reflect d W-B*W)*V-(A*reflect d V-B*V)*W by ring]
    exact dvd_sub (dvd_mul_of_dvd_left w _) (dvd_mul_of_dvd_left v _)
  have dw:=refl_size wdeg.le
  have dv:=refl_size vdeg
  have eq : reflect d W*V-reflect d V*W=0 := by
    apply anti two _ _ low
    · exact natDegree_sub_le _ _ |>.trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add dw vdeg))
        (natDegree_mul_le.trans (Nat.add_le_add dv wdeg.le)))
    · rw [reflect_sub,reflect_mul _ _ dw vdeg,reflect_mul _ _ dv wdeg.le,
          refl_twice,refl_twice]
      ring
  have dvd : W ∣ reflect d W * V := by
    rw [sub_eq_zero.mp eq]
    exact dvd_mul_left _ _
  obtain ⟨f,hf⟩:=prim.dvd_of_dvd_mul_left dvd
  have nz : V≠0 := fun z => by simp [z] at v0
  have both := mul_ne_zero_iff.mp (hf ▸ nz : W * f ≠ 0)
  rw [hf,natDegree_mul both.1 both.2] at vdeg
  have cf : f=C (f.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have f0 : f.coeff 0=1 := by
    rw [hf,mul_coeff_zero,w0,one_mul] at v0
    exact v0
  rw [hf,cf,f0,map_one,mul_one]

#print axioms unique_prefix
end
end PrefixBound
