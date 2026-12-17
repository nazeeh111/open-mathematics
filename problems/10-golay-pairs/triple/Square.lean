import Mathlib.Algebra.Ring.Regular
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.Ring

/-!
A square divisor in the three-column argument. The two scalar numerators
are kept separate, so the descent does not require a prime to be fixed
by the involution. The assertion works in any unique factorization domain.
-/
namespace GolayTriple
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {R : Type*} [CommRing R] {I : Type*}

def Primitive (f : I → R) : Prop :=
  ∀ q : R, Prime q → ¬ ∀ i, q ∣ f i

theorem block_primitive (f g : I → R) (x y : R)
    (hf : Primitive f) (hg : Primitive g) (hxy : IsRelPrime x y) :
    Primitive (Sum.elim (fun i => x * f i) (fun i => y * g i)) := by
  intro q hq h
  have a : q ∣ x := by
    by_contra hh
    exact hf q hq (fun i => (hq.dvd_or_dvd (show q ∣ x * f i from h (.inl i))).resolve_left hh)
  have b : q ∣ y := by
    by_contra hh
    exact hg q hq (fun i => (hq.dvd_or_dvd (show q ∣ y * g i from h (.inr i))).resolve_left hh)
  exact hq.not_unit (hxy a b)

theorem shared_prime {q d t b : R} {A B : I → R}
    (h : ∀ i, d ∣ t * A i - b * B i) (hq : Prime q)
    (hd : q ∣ d) (hB : Primitive B) (ht : q ∣ t) : q ∣ b := by
  by_contra hb
  apply hB q hq
  intro i
  have hh : q ∣ b * B i := by
    have a := dvd_sub (dvd_mul_of_dvd_left ht (A i)) (hd.trans (h i))
    simpa only [sub_sub_cancel] using a
  exact (hq.dvd_or_dvd hh).resolve_left hb

variable [IsDomain R] [UniqueFactorizationMonoid R]

theorem square_factor (A B : I → R) (hA : Primitive A) (hB : Primitive B)
    (p M J D t b : R) (hJ : J ≠ 0) (hp : IsRelPrime J p)
    (hD : J ∣ D) (norm : p * J = D ^ 2 * M + t * b)
    (link : ∀ i, D ∣ t * A i - b * B i) :
    ∃ r k : R, IsUnit k ∧ J = r ^ 2 * k ∧ r ∣ t ∧ r ∣ b := by
  have wf : WellFounded (DvdNotUnit (α := R)) := wellFounded_dvdNotUnit
  induction J using wf.induction generalizing D t b with
  | h J ih =>
    by_cases h : IsUnit J
    · exact ⟨1, J, h, by simp, one_dvd _, one_dvd _⟩
    obtain ⟨q, hq', hd⟩ := WfDvdMonoid.exists_irreducible_factor h hJ
    have hq : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq'
    have hd' := hd.trans hD
    have hnot : ¬ q ∣ p := fun hqp => hq.not_unit (hp hd hqp)
    have product : q ∣ t * b := by
      have z : q ∣ p * J := dvd_mul_of_dvd_right hd _
      rw [norm] at z
      have u : q ∣ D ^ 2 * M := dvd_mul_of_dvd_left (hd'.trans (dvd_pow_self D (by decide : 2 ≠ 0))) _
      simpa only [add_sub_cancel_left] using dvd_sub z u
    have hboth : q ∣ t ∧ q ∣ b := by
      rcases hq.dvd_or_dvd product with ht | hb
      · exact ⟨ht, shared_prime link hq hd' hB ht⟩
      · have rev : ∀ i, D ∣ b * B i - t * A i := by
          intro i
          simpa only [neg_sub] using dvd_neg.mpr (link i)
        exact ⟨shared_prime rev hq hd' hA hb, hb⟩
    have sq : q ^ 2 ∣ J := by
      apply hq.pow_dvd_of_dvd_mul_left 2 hnot
      rw [norm]
      exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd' 2) _)
        (by rw [sq]; exact mul_dvd_mul hboth.1 hboth.2)
    obtain ⟨j, hj⟩ := sq
    obtain ⟨s, hs⟩ := hD
    obtain ⟨x, hx⟩ := hboth.1
    obtain ⟨y, hy⟩ := hboth.2
    have hj0 : j ≠ 0 := by
      intro hj0
      exact hJ (by rw [hj,hj0,mul_zero])
    have rel : DvdNotUnit j J := by
      refine ⟨hj0, q ^ 2, ?_, by rw [hj,mul_comm]⟩
      intro hu
      exact hq.not_unit (isUnit_of_dvd_unit (dvd_pow_self _ (by decide : 2 ≠ 0)) hu)
    let d := j * (q * s)
    have hfactor : D = q * d := by rw [hs,hj]; unfold d; ring
    have nn : p * j = d ^ 2 * M + x * y := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero)
      calc
        q ^ 2 * (p * j) = p * J := by rw [hj]; ring
        _ = _ := by rw [norm,hfactor,hx,hy]; ring
    have ll : ∀ i, d ∣ x * A i - y * B i := by
      intro i
      apply (mul_dvd_mul_iff_left hq.ne_zero).mp
      rw [← hfactor, mul_sub, ← mul_assoc, ← mul_assoc, ← hx, ← hy]
      exact link i
    have hjp : IsRelPrime j p := by
      intro a h1 h2
      exact hp (h1.trans (show j ∣ J by rw [hj]; exact dvd_mul_left _ _)) h2
    obtain ⟨r,k,hk,e,ht,hb⟩ := ih j rel d x y hj0 hjp (dvd_mul_right _ _) nn ll
    refine ⟨q*r,k,hk,?_,?_,?_⟩
    · rw [hj,e]; ring
    · rw [hx]; exact mul_dvd_mul_left q ht
    · rw [hy]; exact mul_dvd_mul_left q hb

#print axioms block_primitive
#print axioms square_factor
end GolayTriple
