import OneSite
import IntegralSupport
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Reduction of a column over the integral Laurent ring. -/
namespace DyadicGolay
open GolayDivision Finset
noncomputable section
set_option maxHeartbeats 3500000
set_option Elab.async false

abbrev B := AddMonoidAlgebra (ZMod 2) ℤ

def red (a : R) : B := Finsupp.mapRange (fun i : ℤ => (i : ZMod 2)) (by simp) a

@[simp] lemma red_at (a : R) (i : ℤ) : red a i = (a i : ZMod 2) :=
  Finsupp.mapRange_apply ..

@[simp] lemma red_zero : red 0 = 0 := by ext i; simp

@[simp] lemma red_add (a b : R) : red (a+b) = red a + red b := by
  ext i
  rw [red_at]
  change ((↑(a i+b i) : ZMod 2))=red a i+red b i
  rw [red_at,red_at,Int.cast_add]

lemma char_two (x : B) : x+x=0 := by
  ext i
  change x i+x i=0
  rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

@[simp] lemma red_neg (a : R) : red (-a)=red a := by
  apply add_left_cancel (a:=red a)
  rw [←red_add,add_neg_cancel,red_zero,char_two]

@[simp] lemma red_sub (a b : R) : red (a-b) = red a + red b := by
  rw [sub_eq_add_neg,red_add,red_neg]

@[simp] lemma red_mul (a b : R) : red (a*b) = red a * red b := by
  ext i
  rw [red_at,mulCoeff,GolaySkew.left_coeff]
  unfold red
  rw [Finsupp.sum_mapRange_index (by intros;exact zero_mul _)]
  simp only [Finsupp.sum,Int.cast_sum,Int.cast_mul,Finsupp.mapRange_apply]

@[simp] lemma red_one : red 1=1 := by
  ext i
  rw [red_at]
  change (((Finsupp.single 0 (1:ℤ) : R) i:ℤ):ZMod 2) =
    (Finsupp.single 0 (1:ZMod 2) : B) i
  simp [Finsupp.single_apply]

lemma red_nat (w : ℕ) (odd : w%2=1) : red (w:R)=1 := by
  obtain ⟨k,r⟩ : ∃ k, w=k+k+1 := ⟨w/2,by omega⟩
  rw [r,Nat.cast_add,Nat.cast_add,Nat.cast_one,red_add,red_add,char_two,zero_add,red_one]

lemma red_dvd (a : R) : red a = 0 ↔ (2:R) ∣ a := by
  rw [show (2:R)=(↑(2:ℕ):R) from rfl,dvd_iff]
  constructor
  · intro t i
    have v : red a i = 0 := by rw [t]; rfl
    rwa [red_at,ZMod.intCast_zmod_eq_zero_iff_dvd] at v
  · intro h
    ext i
    rw [red_at]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)

lemma red_rev {a b : R} (eq : red a=red b) : red (rev a)=red (rev b) := by
  ext i
  rw [red_at,red_at,rev_apply,rev_apply,←red_at,←red_at,eq]

def shift (j : ℤ) : R := Finsupp.single j 1

lemma shift_at (a : R) (j i : ℤ) : (shift j*a) i=a (i-j) := by
  rw [mulCoeff,shift,Finsupp.sum_single_index (by exact zero_mul _),one_mul]

lemma shift_unit (j : ℤ) : shift j*rev (shift j)=1 := by
  have r : rev (shift j)=shift (-j) := Finsupp.mapDomain_single
  rw [r,shift,shift,AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul]
  rfl

lemma shifted {a : R} (t : ternary a) (j : ℤ) : ternary (shift j*a) := by
  intro i
  rw [shift_at]
  exact t _

lemma opposite {a : R} (t : ternary a) : ternary (-a) := by
  intro i
  change -a i= -1 ∨ -a i=0 ∨ -a i=1
  have := t i
  omega

lemma site_left {a b : R} {w : ℕ} (ta : ternary a) (tb : ternary b)
    (mach : a*rev a+b*rev b=(w:R)) {i : ℤ}
    (ai : a i=1) (bi : b i=0) (rest : ∀ k, k≠i → (a k=0 ↔ b k=0)) :
    w=1 ∨ w=5 := by
  have g : (shift (-i)*a)*rev (shift (-i)*a)+(shift (-i)*b)*rev (shift (-i)*b)
        = (Finsupp.single 0 (w:ℤ) : R) := by
    rw [map_mul,map_mul]
    calc
      _ = (shift (-i)*rev (shift (-i)))*(a*rev a+b*rev b) := by ring
      _ = _ := by rw [shift_unit,mach,one_mul,AddMonoidAlgebra.natCast_def]
  have h:=GolayChains.one_site (shifted ta (-i)) (shifted tb (-i))
    (by rw [shift_at,zero_sub,neg_neg,ai]) (by rw [shift_at,zero_sub,neg_neg,bi])
    (by intro k ne;rw [shift_at,shift_at];exact rest _ (by omega)) g
  omega

lemma site_side {a b : R} {w : ℕ} (ta : ternary a) (tb : ternary b)
    (mach : a*rev a+b*rev b=(w:R)) {i : ℤ}
    (ai : a i≠0) (bi : b i=0) (rest : ∀ k, k≠i → (a k=0 ↔ b k=0)) :
    w=1 ∨ w=5 := by
  have u := ta i
  rcases (show a i=1 ∨ a i= -1 by omega) with t|t
  · exact site_left ta tb mach t bi rest
  · refine site_left (opposite ta) tb ?_ ?_ bi ?_
    · rwa [map_neg,neg_mul_neg]
    · change -a i=1
      omega
    · intro k hk
      change -a k=0 ↔ _
      rw [neg_eq_zero,rest k hk]

theorem site {a b : R} {w : ℕ} (ta : ternary a) (tb : ternary b)
    (mach : a*rev a+b*rev b=(w:R)) (un : IsUnit (red (a+b))) :
    w=1 ∨ w=5 := by
  obtain ⟨i,u,hu,nu⟩:=GolaySkew.unit_site un
  have p (k : ℤ) : ((a k+b k:ℤ):ZMod 2)=if i=k then u else 0 := by
    have q : red (a+b) k = (Finsupp.single i u : B) k := congrArg (fun z : B => z k) hu
    rw [red_at,Finsupp.single_apply] at q
    exact q
  have same (k : ℤ) : (2:ℤ) ∣ a k+b k ↔ i≠k := by
    rw [←show ((a k+b k:ℤ):ZMod 2)=0 ↔ (2:ℤ) ∣ a k+b k from
      ZMod.intCast_zmod_eq_zero_iff_dvd _ _,p k]
    by_cases h : i=k <;> simp [h,nu]
  have rest (k : ℤ) (ne : k≠i) : a k=0 ↔ b k=0 := by
    have := (same k).mpr (Ne.symm ne)
    have := ta k
    have := tb k
    omega
  have z := same i
  have := ta i
  have := tb i
  by_cases qi : b i=0
  · exact site_side ta tb mach (by omega) qi rest
  · exact site_side tb ta (by rwa [add_comm]) qi (by omega)
      (fun k h => (rest k h).symm)

#print axioms site
end
end DyadicGolay
