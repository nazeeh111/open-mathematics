import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Monotone interpolation of the retained residues. A map on one
cyclic index is chosen as the largest image of a labeled predecessor.
Preserving weak comparisons of small linear forms suffices. -/

namespace PalletLoading.Waste
open Finset

variable {K A a C c B b D d : ℤ}

/-- The two fractions A/a and C/c agree on all comparisons to
fractions of denominator at most 2K, including equality. -/
def Agree (K A a C c : ℤ) : Prop :=
  ∀ i t : ℤ, -2*K≤i → i≤2*K → (0≤i*A+t*a ↔ 0≤i*C+t*c)

theorem Agree.symm (u : Agree K A a C c) : Agree K C c A a :=
  fun i t lo hi => (u i t lo hi).symm

structure IndexMap (K A a C c : ℤ) (f : ℤ → ℤ) : Prop where
  mono : Monotone f
  period : ∀ x t, f (x+t*a)=f x+t*c
  mark : ∀ i, -K≤i → i≤K → f (i*A)=i*C

private def Best (K A a C c x y : ℤ) : Prop :=
  (∃ i t : ℤ, -K≤i ∧ i≤K ∧ i*A+t*a≤x ∧ y=i*C+t*c) ∧
  ∀ i t : ℤ, -K≤i → i≤K → i*A+t*a≤x → i*C+t*c≤y

private theorem best (hk : 0≤K) (ha : 0<a) (hc : 0<c) (A C x : ℤ) :
    ∃ y, Best K A a C c x y := by
  let S := Icc (-K) K
  let rank (i : ℤ) := (x-i*A)/a
  have ne : S.Nonempty := ⟨0,mem_Icc.mpr ⟨by omega,hk⟩⟩
  obtain ⟨i,mem,top⟩ := exists_max_image S (fun i => i*C+rank i*c) ne
  obtain ⟨lo,hi⟩ := mem_Icc.mp mem
  refine ⟨_,⟨i,rank i,lo,hi,?_,rfl⟩,?_⟩
  · have e : rank i*a≤x-i*A := (Int.le_ediv_iff_mul_le ha).mp le_rfl
    omega
  · intro j t low high fits
    have u : t≤rank j := (Int.le_ediv_iff_mul_le ha).mpr (by omega)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right u hc.le)).trans
      (top j (mem_Icc.mpr ⟨low,high⟩))

theorem interpolate (hk : 0≤K) (ha : 0<a) (hc : 0<c) (u : Agree K A a C c) :
    ∃ f, IndexMap K A a C c f := by
  choose f h using best hk ha hc A C
  refine ⟨f,?_,?_,?_⟩
  · intro x y le
    obtain ⟨i,t,lo,hi,fits,eq⟩ := (h x).1
    rw [eq]
    exact (h y).2 i t lo hi (fits.trans le)
  · intro x t
    apply le_antisymm
    · obtain ⟨i,r,lo,hi,fits,eq⟩ := (h (x+t*a)).1
      have old := (h x).2 i (r-t) lo hi (by rw [sub_mul]; omega)
      rw [sub_mul] at old
      omega
    · obtain ⟨i,r,lo,hi,fits,eq⟩ := (h x).1
      have new := (h (x+t*a)).2 i (r+t) lo hi (by rw [add_mul]; omega)
      rw [add_mul] at new
      omega
  · intro i lo hi
    apply le_antisymm
    · obtain ⟨j,t,low,high,fits,eq⟩ := (h (i*A)).1
      have sign := (u (i-j) (-t) (by omega) (by omega)).mp (by rw [sub_mul,neg_mul]; omega)
      rw [sub_mul,neg_mul] at sign
      omega
    · simpa using (h (i*A)).2 i 0 lo hi (by simp)

/-- The adjacent lower fraction lies on the same side of every
small comparison as the upper one, with equality decided by i. -/
private theorem adjacent (ha : 0<a) (large : 2*K<b)
    (det : A*b-B*a=1) {i t : ℤ} (lo : -2*K≤i) (hi : i≤2*K) :
    0≤i*B+t*b ↔ 0<i*A+t*a ∨ (i*A+t*a=0 ∧ i≤0) := by
  have e : (i*B+t*b)*a=(i*A+t*a)*b-i := by
    linarith only [congrArg (fun z => i*z) det]
  have y : 0≤(i*B+t*b)*a ↔ 0≤i*B+t*b :=
    ⟨fun h => nonneg_of_mul_nonneg_left h ha,fun h => mul_nonneg h ha.le⟩
  rw [← y,e]
  rcases lt_trichotomy (i*A+t*a) 0 with neg|eq|pos
  · have v := mul_le_mul_of_nonneg_right (show i*A+t*a≤ -1 by omega)
      (show 0≤b by omega)
    rw [neg_one_mul] at v
    omega
  · rw [eq,zero_mul]
    omega
  · have v := mul_le_mul_of_nonneg_right (show 1≤i*A+t*a by omega)
      (show 0≤b by omega)
    rw [one_mul] at v
    omega

theorem Agree.adjacent (u : Agree K A a C c)
    (ha : 0<a) (hc : 0<c) (big : 2*K<b) (large : 2*K<d)
    (det : A*b-B*a=1) (det' : C*d-D*c=1) : Agree K B b D d := by
  intro i t lo hi
  have f := u i t lo hi
  have g := u (-i) (-t) (by omega) (by omega)
  rw [neg_mul,neg_mul,neg_mul,neg_mul] at g
  rw [Waste.adjacent ha big det lo hi,Waste.adjacent hc large det' lo hi]
  omega

#print axioms interpolate
#print axioms Agree.adjacent
end PalletLoading.Waste
