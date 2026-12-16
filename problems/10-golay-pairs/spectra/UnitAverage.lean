import Moment

/-! An integral scaled two-square norm of folded mass one
has all its other folded coefficients zero. -/
namespace ShortSpectra
open GolayShort GolayDivision
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def represented (x : R) : Prop :=
  ∃ (d : ℕ) (a b : R), 0<d ∧ (d:R)*x=gram a b

variable (p : Period)

lemma symmetric {x : R} (h : represented x) : rev x=x := by
  obtain ⟨d,a,b,hd,g⟩:=h
  apply scalar_cancel hd
  have r:=congrArg rev g
  rw [map_mul,map_natCast,rev_gram] at r
  exact r.trans g.symm

lemma nonnegative {x : R} (h : represented x) : 0≤avg p x := by
  obtain ⟨d,a,b,hd,g⟩:=h
  have c:=(fold_gram p a b).1
  rw [←g,avg_nat] at c
  exact nonneg_of_mul_nonneg_right c (by omega : (0:ℤ)<d)

lemma scale (a b f : R) : gram (f*a) (f*b)=f*rev f*gram a b := by
  simp only [gram,map_mul]
  ring

lemma D_zero (a f : R) {i s : ℤ} (hs : s=1 ∨ s= -1)
    (hf : f=bin i s) (h : B p ∣ f*a) : B p ∣ f*D (a*rev a) := by
  have g:=map_dvd rev h
  rw [map_mul] at g
  have v : B p ∣ f*rev a := by
    have j:= (flip_bin p.sign p.k).trans g
    have r : rev f ∣ f := by
      have t:=map_dvd rev (show f ∣ rev f by rw [hf];exact flip_bin hs i)
      rw [double_rev] at t
      exact t
    exact j.trans (mul_dvd_mul_right r _)
  rw [D_prod,show f*(D a*rev a+a*D (rev a))=
      D a*(f*rev a)+f*a*D (rev a) by ring]
  exact dvd_add (dvd_mul_of_dvd_right v _) (dvd_mul_of_dvd_left h _)

lemma off_lower {x : R} (h : represented x) (m : avg p x=1)
    {i s : ℤ} (hi : 0<i) (hik : i<p.k) (hs : s=1 ∨ s= -1) :
    0 ≤ avg p (atom i s*x) := by
  by_contra! bad
  let f:=bin i s
  let u:=atom i s
  have eq : avg p (f*rev f*x)=0 := by
    have z : u*rev u=1 := by
      unfold u
      rw [flip_atom,AddMonoidAlgebra.single_mul_single,add_neg_cancel,
        show s*s=1 by rcases hs with rfl|rfl <;> decide,←AddMonoidAlgebra.one_def]
    have v : avg p (rev u*x)=avg p (u*x) := by
      rw [←avg_rev p (u*x),map_mul rev u x,symmetric h]
    have pos : 0≤avg p (f*rev f*x) := by
      apply nonnegative
      obtain ⟨d,a,b,hd,g⟩:=h
      refine ⟨d,f*a,f*b,hd,?_⟩
      rw [scale,←g,mul_left_comm (d:R)]
    have r : f*rev f*x=x+x+u*x+rev u*x := by
      rw [show f=1+u by rfl,map_add,map_one]
      calc
        _ = x+u*rev u*x+u*x+rev u*x := by ring
        _ = _ := by rw [z,one_mul]
    rw [r,map_add,map_add,map_add,v,m] at pos ⊢
    change avg p (u*x)<0 at bad
    omega
  obtain ⟨d,a,b,hd,g⟩:=h
  have w : (d:R)*(f*rev f*x)=gram (f*a) (f*b) := by rw [scale,←g,mul_left_comm (d:R)]
  obtain ⟨ua,ub⟩:=(fold_gram p (f*a) (f*b)).2 (by rw [←w,avg_nat,eq,mul_zero])
  have q : avg p (f*D x)=0 := by
    have r : B p ∣ f*D (gram a b) := by
      rw [gram,D_add,mul_add]
      exact dvd_add (D_zero p a f hs rfl ua) (D_zero p b f hs rfl ub)
    rw [←g,D_prod,D_const,zero_mul,zero_add,mul_left_comm f (d:R)] at r
    have t:=avg_zero p r
    rw [avg_nat] at t
    exact (mul_eq_zero.mp t).resolve_left (by omega)
  have z:=moment p (f*x)
  have dl : D f*x=(i:R)*(u*x) := by unfold f u;rw [D_bin,mul_assoc]
  have b1 : avg p (u*x)= -1 := by
    have j : avg p (f*x)=0 := by
      have v : B p ∣ (d:R)*(f*x) := by
        rw [mul_left_comm (d:R) f,g,gram,mul_add,←mul_assoc f,←mul_assoc f]
        exact dvd_add (dvd_mul_of_dvd_left ua _) (dvd_mul_of_dvd_left ub _)
      have t:=avg_zero p v
      rw [avg_nat] at t
      exact (mul_eq_zero.mp t).resolve_left (by omega)
    rw [show f=1+u by rfl,add_mul,one_mul,map_add,m] at j
    omega
  rw [D_prod,map_add,q,add_zero,dl,avg_int,b1,mul_neg_one,dvd_neg] at z
  exact (not_le.mpr hik) (Int.le_of_dvd hi z)

theorem unit_average {x : R} (h : represented x) (m : avg p x=1)
    {i : ℤ} (hi : 0<i) (hik : i<p.k) :
    avg p (atom i 1*x)=0 := by
  have a:=off_lower p h m hi hik (Or.inl rfl)
  have b:=off_lower p h m hi hik (Or.inr rfl)
  rw [←neg_atom,neg_mul,map_neg] at b
  omega

#print axioms unit_average
end
end ShortSpectra
