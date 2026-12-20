import Mathlib.Data.Int.GCD
import ColumnSlopes

/-! The arithmetic dichotomy for the large beta range in the height theorem.
The signed long side is t. No geometric packing predicate is assumed. -/
namespace PalletLoading.Height
variable {a t m F β i z k L q : ℤ}

def SplitSlope (a t β m F : ℤ) : Prop :=
  ∃ j r : ℤ, 0 < j ∧ j ≤ β ∧ 0 < r ∧ a ∣ r+j*t ∧ m*r ≤ j*F

def Strict (a t m F : ℤ) : Prop :=
  F < a ∧ ∀ j r : ℤ, 0 < j → j < m → 0 ≤ r → a ∣ r+j*t → F < r

private lemma inverse (ha : 4 ≤ a) (ht : Int.gcd a t = 1) :
    ∃ i : ℤ, 0<i ∧ i<a ∧ a ∣ 1+i*t := by
  have h := Int.gcd_eq_gcd_ab a t
  rw [ht, Nat.cast_one] at h
  let x := -Int.gcdB a t
  have dx : a ∣ 1+x*t := by
    refine ⟨Int.gcdA a t, ?_⟩
    dsimp [x]
    linarith
  have d : a ∣ 1+(x%a)*t := by
    rw [Int.emod_def,show 1+(x-a*(x/a))*t=1+x*t-a*((x/a)*t) by ring]
    exact dvd_sub dx (dvd_mul_right _ _)
  refine ⟨x%a,?_,Int.emod_lt_of_pos _ (by omega),d⟩
  have n := Int.emod_nonneg x (show a≠0 by omega)
  apply lt_of_not_ge
  intro hn
  rw [show x%a=0 by omega,zero_mul,add_zero] at d
  have := Int.le_of_dvd (by decide) d
  omega

private lemma low (up : m ≤ a) (f : 0 < F)
    (hm : a ∣ F+m*t) (hi : 0<i) (d : a ∣ 1+i*t) : m ≤ i*F := by
  have dh : a ∣ m-i*F := by
    rw [show m-i*F = m*(1+i*t)-i*(F+m*t) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right hm _)
  apply le_of_not_gt
  intro e
  have : a ≤ m-i*F := Int.le_of_dvd (by omega) dh
  have := mul_pos hi f
  omega

private lemma companion (hz : 0<z) (hβ : z ≤ β) (h : β < a) :
    ∃ L k : ℤ, 0<L ∧ 0<k ∧ k ≤ β ∧ β < k+z ∧ a=k+z*L := by
  let x := a-β+z-1
  let L := x/z
  let k := a-z*L
  have e : a=k+z*L := by dsimp [k]; ring
  have n := Int.emod_nonneg x (show z≠0 by omega)
  have u := Int.emod_lt_of_pos x hz
  have d : x%z = x-z*L := Int.emod_def _ _
  have r : x=a-β+z-1 := rfl
  refine ⟨L,k,?_,by omega,by omega,by omega,e⟩
  apply lt_of_not_ge
  intro u'
  have := mul_nonpos_of_nonneg_of_nonpos hz.le u'
  omega

private lemma summable (hz : a ∣ z*t-1) (hm : a ∣ F+m*t) : a ∣ m+z*F := by
  rw [show m+z*F = z*(F+m*t)-m*(z*t-1) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_right hz _)

private lemma strict (d : a ∣ z*t-1) (hz : 0<z) (f : 0<F)
    (e : m+z*F=a) (hm : 0<m) : Strict a t m F := by
  constructor
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) f.le
    linarith
  intro j r h l hr div
  have w : a ≤ j+z*r := Int.le_of_dvd (by have := mul_nonneg hz.le hr; omega)
    (summable d div)
  apply lt_of_not_ge
  intro h'
  have := mul_le_mul_of_nonneg_left h' hz.le
  omega

/-- For either sign either a ratio suffices for a partition or the
opposite residue one occurs by beta. When m<a one also obtains the
strict minimum or the two-gap data with one middle group. -/
theorem height_cases (ha : 4 ≤ a) (unit : Int.gcd a t=1) (bt : a-2 ≤ 2*β)
    (lt : β<m) (upper : m≤a) (hf : 0<F) (div : a ∣ F+m*t) :
    SplitSlope a t β m F ∨
    ∃ z : ℤ, 0<z ∧ z≤β ∧ a ∣ z*t-1 ∧
    (m=a ∨ Strict a t m F ∨
      ∃ k L q : ℤ, 0<k ∧ k≤β ∧ 0<L ∧ a ∣ L+k*t ∧
        a=k+z*L ∧ β<k+z ∧ 2≤q ∧ m=q*k+z ∧ F=q*L-1) := by
  by_cases yes : SplitSlope a t β m F
  · exact Or.inl yes
  obtain ⟨i,pi,ia,di⟩ := inverse ha unit
  have hi : β < i := by
    apply lt_of_not_ge
    intro e
    exact yes ⟨i,1,pi,e,by decide,di,by rw [mul_one]; exact low upper hf div pi di⟩
  let z := a-i
  have pz : 0<z := by dsimp [z]; omega
  have dz : a ∣ z*t-1 := by
    rw [show z*t-1=a*t-(1+i*t) by dsimp [z]; ring]
    exact dvd_sub (dvd_mul_right _ _) di
  have lim : z≤β := by
    apply le_of_not_gt
    intro he
    have double : a=z*2 := by have : z=a-i := rfl; omega
    have za : z ∣ a := ⟨2,double⟩
    have zo : z ∣ (1:ℤ) := by
      rw [show (1:ℤ)=z*t-(z*t-1) by ring]
      exact dvd_sub (dvd_mul_right _ _) (za.trans dz)
    have := Int.le_of_dvd (by decide) zo
    omega
  refine Or.inr ⟨z,pz,lim,dz,?_⟩
  by_cases ma : m=a
  · exact Or.inl ma
  have ml : m<a := by omega
  obtain ⟨L,k,pL,pk,kb,bs,idn⟩ := companion (a:=a) pz lim (by omega)
  have dk : a ∣ L+k*t := by
    rw [show L+k*t=a*t-L*(z*t-1) by rw [idn]; ring]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right dz _)
  have high : k*F<m*L := by
    apply lt_of_not_ge
    intro e
    exact yes ⟨k,L,pk,kb,pL,dk,e⟩
  obtain ⟨q,eq⟩ := summable dz div
  have pq : 0<q := by
    apply lt_of_not_ge
    intro he
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤a by omega) he
    have := mul_pos pz hf
    omega
  by_cases one : q=1
  · rw [one,mul_one] at eq
    exact Or.inr (Or.inl (strict dz pz hf eq (by omega)))
  have md : m=q*k+(q*L-F)*z := by
    rw [idn] at eq
    linarith
  have de : m*L-k*F = a*(q*L-F) := by
    rw [idn,md]
    ring
  have npos : 0<q*L-F := by
    apply lt_of_not_ge
    intro h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤a by omega) h
    omega
  have ne : q*L-F=1 := by
    apply le_antisymm _ (by omega)
    apply le_of_not_gt
    intro h
    have d1 := mul_le_mul_of_nonneg_right (show 2 ≤ q by omega) pk.le
    have d2 := mul_le_mul_of_nonneg_right (show 2 ≤ q*L-F by omega) pz.le
    linarith only [d1,d2,md,ml,bt,show β+1≤k+z by omega]
  rw [ne,one_mul] at md
  exact Or.inr (Or.inr ⟨k,L,q,pk,kb,pL,dk,idn,bs,by omega,md,by omega⟩)

/-- The shift and area calculation of the construction, for all copy counts. -/
theorem bridge_cost (D a d i j n L τ : ℤ) :
    (D-d)+d=D ∧ (D-d)+(d-a)=D-a ∧ (D-a)+a=D ∧
    (D-d)*(i*L-n*τ)+i*d*L+n*(a-d)*τ+j*(D-a)*L+a*(j*L-n*τ)
      = D*((i+j)*L-n*τ) := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring

#print axioms height_cases
#print axioms bridge_cost
end PalletLoading.Height
