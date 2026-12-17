import Mathlib.Tactic.NormNum
import LaurentDiv
import LaurentEnds

/-! A ternary complementary pair with one site in the symmetric difference.
The exceptional coefficient is normalized to +1 at the origin in the first row.
All equations are identities of integral Laurent polynomials. -/
open Finset GolayDivision
namespace GolayChains
noncomputable section
set_option maxHeartbeats 4000000
set_option Elab.async false

private lemma plus_at (x y : R) (i : ℤ) : (x+y) i = x i+y i := rfl
private lemma sub_at (x y : R) (i : ℤ) : (x-y) i = x i-y i := rfl
private lemma neg_at (x : R) (i : ℤ) : (-x) i = -(x i) := rfl
private lemma eval_at (i : ℤ) {x y : R} (h : x=y) : x i = y i :=
  congrArg (fun z : R => z i) h

private lemma twice_at (a : R) (i : ℤ) : (2*a) i = 2*a i := by
  rw [two_mul,plus_at,two_mul]

private lemma one_at (i : ℤ) : (1 : R) i = if i=0 then 1 else 0 := by
  change (Finsupp.single 0 (1:ℤ) : R) i = _
  simp [Finsupp.single_apply,eq_comm]

private lemma single_at (w i : ℤ) :
    (Finsupp.single 0 w : R) i = if i=0 then w else 0 := by
  simp [Finsupp.single_apply,eq_comm]

/-- A nonzero sign polynomial cannot absorb a nonconstant symmetric parity
pattern in a product of no larger radius. -/
lemma radius {f d c z : R} (hf : ternary f) (hne : f ≠ 0)
    (fs : ∀ i, f i % 2 = f (-i) % 2)
    (ds : ∀ i, d i % 2 = d (-i) % 2) (dz : d 0 = 0)
    (supp : ∀ i, i ≠ 0 → f i = 0 → c i = 0)
    (rel : f*d = c+2*z) : ∀ i, 2 ∣ d i := by
  let e : R := Finsupp.mapRange (fun x : ℤ => x%2) (by decide) d
  have he (i : ℤ) : e i = d i % 2 := Finsupp.mapRange_apply ..
  have he' (i : ℤ) : e i = e (-i) := by rw [he,he,ds]
  have hmul : (↑(2:ℕ) : R) ∣ d-e := by
    rw [dvd_iff]
    intro i
    rw [sub_at,he]
    omega
  obtain ⟨q,hq⟩ := hmul
  simp only [Nat.cast_ofNat] at hq
  have hprod : f*e=c+2*(z-f*q) := by
    rw [show e=d-2*q by rw [← hq]; ring]
    rw [mul_sub,rel]
    ring
  intro i
  by_contra bad
  have hi : i ∈ e.support := Finsupp.mem_support_iff.mpr (by rw [he]; omega)
  have ne := Finsupp.support_nonempty_iff.mpr hne
  have ne' : e.support.Nonempty := ⟨i,hi⟩
  let x := f.support.max' ne
  let y := e.support.max' ne'
  have hx : x ∈ f.support := max'_mem _ _
  have hy : y ∈ e.support := max'_mem _ _
  have xn := Finsupp.mem_support_iff.mp hx
  have yn := Finsupp.mem_support_iff.mp hy
  have xneg : -x ∈ f.support := by
    rw [Finsupp.mem_support_iff]
    have a := fs x
    have b := hf x
    omega
  have yneg : -y ∈ e.support := Finsupp.mem_support_iff.mpr (by rw [←he']; exact yn)
  have ax : -x ≤ x := le_max' _ _ xneg
  have ay : -y ≤ y := le_max' _ _ yneg
  have ynz : y ≠ 0 := by
    intro h
    rw [he,h,dz] at yn
    exact yn rfl
  have out : f (x+y) = 0 := by
    by_contra hn
    have le : x+y ≤ x := le_max' _ _ (Finsupp.mem_support_iff.mpr hn)
    omega
  have key : (f*e) (x+y)=f x * e y := AddMonoidAlgebra.mul_apply_add_eq_mul_of_uniqueAdd
    (f:=f) (g:=e) (by
      intro j k hj hk eq
      have a : j ≤ x := le_max' _ j hj
      have b : k ≤ y := le_max' _ k hk
      omega)
  have ey : e y = 1 := by rw [he] at yn ⊢; omega
  rw [hprod,plus_at,twice_at,supp _ (by omega) out,ey,mul_one] at key
  have := hf x
  omega

/-- The common part is skew and its two halves are negatives of one
another's reversals. No hypothesis on the shared signs or span is needed. -/
theorem halves {u v : R} {w : ℤ}
    (hu : ternary u) (hv : ternary v) (hz : u 0=0 ∧ v 0=0)
    (sep : ∀ i, u i = 0 ∨ v i = 0)
    (h : (1+(u+v))*rev (1+(u+v))+(u-v)*rev (u-v) =
            (Finsupp.single 0 w : R)) :
    v = -rev u := by
  let f := u+v
  let c := u*rev u + v*rev v
  have hf : ternary f := by
    intro i
    have := sep i
    have a := hu i
    have b := hv i
    simp only [f,plus_at]
    omega
  have main : 1+f+rev f+2*c=(Finsupp.single 0 w : R) := by
    rw [←h]
    simp only [f,c,map_add,map_one,map_sub]
    ring
  have off (i : ℤ) (hi : i ≠ 0) : f i + f (-i) + 2*c i = 0 := by
    have a := eval_at i main
    simpa only [plus_at,one_at,single_at,if_neg hi,zero_add,twice_at,rev_apply] using a
  have fs (i : ℤ) : f i % 2 = f (-i) % 2 := by
    by_cases z : i=0
    · simp [z]
    have := off i z
    omega
  have supp (i : ℤ) (hi : i≠0) (z : f i=0) : c i=0 := by
    have a := off i hi
    have b := fs i
    have s := hf (-i)
    omega
  by_cases empty : f=0
  · ext i
    have z (k : ℤ) : u k=0 ∧ v k=0 := by
      have a := eval_at k empty
      have b := sep k
      change u k + v k = 0 at a
      omega
    rw [neg_at,rev_apply,(z i).2,(z (-i)).1,neg_zero]
  have hd : (↑(2:ℕ) : R) ∣ f-rev f := by
    rw [dvd_iff]
    intro i
    rw [sub_at,rev_apply]
    have := fs i
    omega
  obtain ⟨r,hr⟩:=hd
  simp only [Nat.cast_ofNat] at hr
  let d := v-rev u
  let z := v*r-u*rev u
  have rel : f*d=c+2*z := by
    calc
      _ = c+v*(f-rev f)-2*(u*rev u) := by
        simp only [f,d,c,map_add]
        ring
      _ = _ := by rw [hr]; unfold z; ring
  have ds (i : ℤ) : d i % 2 = d (-i) % 2 := by
    have t := fs i
    simp only [f,d,plus_at,sub_at,rev_apply,neg_neg] at t ⊢
    omega
  have dz : d 0=0 := by simp only [d,sub_at,rev_apply,neg_zero,hz.1,hz.2,sub_zero]
  have ev := radius hf empty fs ds dz supp rel
  have dv : (↑(2:ℕ) : R) ∣ d := (dvd_iff 2 d).mpr ev
  obtain ⟨p,hp⟩ := dv
  simp only [Nat.cast_ofNat] at hp
  have ec : c=2*(f*p-z) := by
    rw [hp] at rel
    rw [mul_sub,←mul_assoc,mul_comm 2 f,mul_assoc,rel]
    ring
  have skew (i : ℤ) : f i + f (-i) = 0 := by
    by_cases t : i = 0
    · simp only [t,neg_zero,f,plus_at,hz.1,hz.2,add_zero]
    have a := off i t
    rw [ec,twice_at] at a
    have b := hf i
    have g := hf (-i)
    omega
  ext i
  have a := skew i
  have b := ev i
  simp only [f,d,plus_at,sub_at,neg_at,rev_apply] at a b ⊢
  have s := sep i
  have t := sep (-i)
  have c₁ := hv i
  have c₂ := hu (-i)
  omega

/-- If the two supports differ precisely at the normalized central sign,
then the weight is one or five. -/
theorem one_site {a b : R} {w : ℤ} (ha : ternary a) (hb : ternary b)
    (ha0 : a 0=1) (hb0 : b 0=0)
    (same : ∀ i : ℤ, i ≠ 0 → (a i=0 ↔ b i=0))
    (h : a*rev a+b*rev b=(Finsupp.single 0 w : R)) :
    w=1 ∨ w=5 := by
  let f := a-1
  have ff (i : ℤ) : f i=a i-(if i=0 then 1 else 0) := by
    rw [show f=a-1 from rfl,sub_at,one_at]
  have pair (i : ℤ) : (f i = 0 ∧ b i = 0) ∨
      ((f i=1 ∨ f i= -1) ∧ (b i=1 ∨ b i= -1)) := by
    rw [ff]
    by_cases t : i=0
    · simp [t,ha0,hb0]
    have := same i t
    have x := ha i
    have y := hb i
    rw [if_neg t]
    omega
  have dv : (↑(2:ℕ) : R) ∣ f+b := by
    rw [dvd_iff]
    intro i
    rw [plus_at]
    have := pair i
    omega
  obtain ⟨u,hu⟩ := dv
  simp only [Nat.cast_ofNat] at hu
  let v := f-u
  have point (i : ℤ) : u i = -1 ∨ u i=0 ∨ u i=1 := by
    have q := eval_at i hu
    rw [plus_at,twice_at] at q
    have := pair i
    omega
  have pieces (i : ℤ) : (u i=0 ∨ v i=0) ∧ (v i= -1 ∨ v i=0 ∨ v i=1) := by
    have q := eval_at i hu
    rw [plus_at,twice_at] at q
    have := pair i
    simp only [v,sub_at]
    omega
  have hz : u 0=0 ∧ v 0=0 := by
    have q := eval_at 0 hu
    rw [plus_at,twice_at,ff,if_pos rfl] at q
    rw [ha0,hb0,sub_self,add_zero] at q
    have zeroU : u 0=0 := (mul_eq_zero.mp q.symm).resolve_left (by decide)
    exact ⟨zeroU,by rw [show v=f-u from rfl,sub_at,ff,if_pos rfl,ha0,sub_self,zeroU,sub_zero]⟩
  have aa : a = 1+(u+v) := by unfold v f; ring
  have bb : b = u-v := by
    have y : b=2*u-f := by rw [←hu]; ring
    unfold v
    rw [y]
    ring
  rw [aa,bb] at h
  have e := halves point (fun i => (pieces i).2) hz (fun i => (pieces i).1) h
  rw [e] at h
  have key : 1+4*(u*rev u)=(Finsupp.single 0 w : R) := by
    rw [←h]
    simp only [map_add,map_sub,map_neg,map_one,double_rev]
    ring
  have site : u*rev u=(Finsupp.single 0 ((u*rev u) 0) : R) := by
    ext i
    by_cases t : i=0
    · simp [t]
    have q := eval_at i key
    simp only [plus_at,one_at,single_at,if_neg t,zero_add] at q
    have four (x : R) : (4*x) i=4*x i := by simpa using scalar 4 x i
    rw [four] at q
    rw [single_at,if_neg t]
    omega
  have k := eval_at 0 key
  have four (x : R) : (4*x) 0=4*x 0 := by simpa using scalar 4 x 0
  simp only [plus_at,one_at,single_at,four,if_pos rfl] at k
  by_cases t : (u*rev u) 0=0
  · left
    rw [t,mul_zero,add_zero] at k
    exact k.symm
  obtain ⟨i,x,hx⟩ := GolaySkew.divisor_site t site
  have y := point i
  rw [hx,Finsupp.single_eq_same] at y
  have r : rev (Finsupp.single i x : R)=(Finsupp.single (-i) x : R) :=
    Finsupp.mapDomain_single
  rw [hx,r,AddMonoidAlgebra.single_mul_single,add_neg_cancel,Finsupp.single_eq_same] at t k
  rcases y with rfl | rfl | rfl <;> norm_num at t k <;> omega

#print axioms radius
#print axioms halves
#print axioms one_site
end
end GolayChains
