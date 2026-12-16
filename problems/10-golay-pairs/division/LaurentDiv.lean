import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact division in the integral Laurent polynomial ring. The coefficient
and reversal formulas follow TernaryProductLaurent.lean. -/
namespace GolayDivision
open Finset
open scoped Pointwise
set_option maxHeartbeats 3000000
set_option Elab.async false
noncomputable section

abbrev R := AddMonoidAlgebra ℤ ℤ

noncomputable def rev : R →+* R :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (-AddMonoidHom.id ℤ)

@[simp] theorem rev_apply (a : R) (i : ℤ) : rev a i = a (-i) := by
  have h := Finsupp.mapDomain_apply (f := fun j : ℤ => -j) neg_injective a (-i)
  simpa [rev,AddMonoidAlgebra.mapDomainRingHom] using h

@[simp] theorem double_rev (a : R) : rev (rev a)=a := by
  ext i; simp

def ternary (a : R) : Prop := ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1


theorem mulCoeff (a b : R) (k : ℤ) :
    (a*b) k = a.sum (fun i v => v * b (k-i)) := by
  classical
  rw [AddMonoidAlgebra.mul_apply,Finsupp.sum,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finsupp.sum,Finset.sum_eq_single (k-i)]
  · simp
  · intro j _ hji; simp [show i+j≠k by omega]
  · intro hj
    simp [show b (k-i) = 0 by simpa using hj]

theorem revDot (u x : R) (k : ℤ) :
    (rev u*x) k = ∑ i ∈ u.support, u i*x (k+i) := by
  rw [mulCoeff]
  change (Finsupp.mapDomain (fun j : ℤ => -j) u).sum _ = _
  rw [Finsupp.sum_mapDomain_index]
  · simp [Finsupp.sum]
  · simp
  · intros; apply add_mul

theorem sumOn (u x : R) (k : ℤ) (s : Finset ℤ) (hs : u.support ⊆ s) :
    (rev u*x) k = ∑ i ∈ s, u i*x (k+i) := by
  rw [revDot]
  apply Finset.sum_subset hs
  intro i _ hi; simp [show u i=0 by simpa using hi]



lemma scalar (n : ℕ) (a : R) (i : ℤ) : ((n:R)*a) i=(n:ℤ)*a i := by
  rw [AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_mul_apply,neg_zero,zero_add]

lemma scalar_cancel {n : ℕ} (hn : 0<n) {a b : R} (h : (n:R)*a=(n:R)*b) : a=b := by
  ext i
  have t:=congrArg (fun x : R => x i) h
  change ((n:R)*a) i=((n:R)*b) i at t
  rw [scalar,scalar] at t
  exact mul_left_cancel₀ (by omega : (n:ℤ)≠0) t

theorem dvd_iff (n : ℕ) (f : R) :
    (n:R) ∣ f ↔ ∀ i, (n:ℤ) ∣ f i := by
  constructor
  · rintro ⟨q,rfl⟩ i
    exact ⟨q i, scalar n q i⟩
  · intro h
    refine ⟨Finsupp.mapRange (fun x : ℤ => x/n) (Int.zero_ediv _) f, ?_⟩
    ext i
    rw [scalar,Finsupp.mapRange_apply, Int.mul_ediv_cancel' (h i)]

def starter (x : R) : Prop :=
  (x 0=1 ∨ x 0= -1) ∧ ∀ i ∈ x.support, 0≤i

theorem cancel_head {n : ℕ} {x f : R} (hx : starter x)
    (hf : (n:R) ∣ x*f) : (n:R) ∣ f := by
  classical
  rw [dvd_iff] at hf ⊢
  by_contra! bad
  let s:=f.support.filter (fun i => ¬(n:ℤ) ∣ f i)
  have ns : s.Nonempty := by
    obtain ⟨i,hi⟩ := bad
    refine ⟨i,mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,hi⟩⟩
    intro t; rw [t] at hi;exact hi (dvd_zero _)
  let i:=s.min' ns
  obtain ⟨_,no⟩:=mem_filter.mp (show i∈s from min'_mem s ns)
  have h0 : 0∈x.support := Finsupp.mem_support_iff.mpr (by have:=hx.1;omega)
  have t:=hf i
  rw [mulCoeff,Finsupp.sum,←add_sum_erase _ _ h0, sub_zero] at t
  have ok : (n:ℤ) ∣ ∑ j ∈ x.support.erase 0, x j * f (i-j) := by
    refine dvd_sum fun j hj => dvd_mul_of_dvd_right ?_ _
    obtain ⟨nz,mem⟩:=mem_erase.mp hj
    have p:=hx.2 j mem
    by_contra ne
    have m : i-j ∈ s := by
      refine mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,ne⟩
      intro z; rw [z] at ne; exact ne (dvd_zero _)
    have le : i≤i-j := min'_le s _ m
    omega
  have d:=(dvd_add_left ok).mp t
  rcases hx.1 with u|u <;> simp [u,no] at d

def model (u v e f : R) := u*e-rev v*f
def mate (u v e f : R) := v*e+rev u*f

/-- No assumption on the signs, mass or size of the output is needed. -/
theorem divide {n : ℕ} (hn : 0<n) {x y u v a b : R}
    (hx : starter x)
    (gram : u*rev u+v*rev v=(n:R))
    (proj : x*rev u+y*rev v=(n:R))
    (cross : (n:R) ∣ x*v-y*u) :
    (n:R) ∣ x*b-y*a ↔ ∃ e f, a=model u v e f ∧ b=mate u v e f := by
  constructor
  · intro det
    have de : (n:R) ∣ rev u*a+rev v*b := by
      apply cancel_head hx
      rw [show x*(rev u*a+rev v*b)=(x*rev u+y*rev v)*a+(x*b-y*a)*rev v by ring,proj]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left det _)
    have df : (n:R) ∣ u*b-v*a := by
      apply cancel_head hx
      rw [show x*(u*b-v*a)=(x*b-y*a)*u-(x*v-y*u)*a by ring]
      exact dvd_sub (dvd_mul_of_dvd_left det _) (dvd_mul_of_dvd_left cross _)
    obtain ⟨e,he⟩:=de
    obtain ⟨f,hf⟩:=df
    refine ⟨e,f,scalar_cancel hn ?_,scalar_cancel hn ?_⟩
    · unfold model
      rw [mul_sub,mul_left_comm (n:R) u,mul_left_comm (n:R) (rev v),←he,←hf,←gram]
      ring
    · unfold mate
      rw [mul_add,mul_left_comm (n:R) v,mul_left_comm (n:R) (rev u),←he,←hf,←gram]
      ring
  · rintro ⟨e,f,rfl,rfl⟩
    unfold model mate
    rw [show x*(v*e+rev u*f)-y*(u*e-rev v*f) =
      (x*v-y*u)*e+(x*rev u+y*rev v)*f by ring,proj]
    exact dvd_add (dvd_mul_of_dvd_left cross _) (dvd_mul_right _ _)

#print axioms divide
end
end GolayDivision
