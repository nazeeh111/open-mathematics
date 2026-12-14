import Binomial
import Tallies

/-! Two exceptional sites would make the two rows reciprocal modulo
two. This gives a shorter integral column of forbidden odd energy. -/
namespace GolayShort
open GolayDivision Finset
open scoped Pointwise
set_option maxHeartbeats 3500000
set_option Elab.async false
noncomputable section


variable {f : Frame} {a b p q : R}

def mon (i : ℤ) : R := atom i 1

lemma mon_product (i j : ℤ) : mon i*mon j=mon (i+j) := by
  rw [mon,mon,mon,AddMonoidAlgebra.single_mul_single,one_mul]

@[simp] lemma mon_zero : mon 0=1 := by rw [mon,atom,←AddMonoidAlgebra.one_def]
@[simp] lemma mon_flip (i : ℤ) : rev (mon i)=mon (-i) := flip_atom _ _
@[simp] lemma mon_inverse (i : ℤ) : mon i*mon (-i)=1 := by
  rw [mon_product,add_neg_cancel,mon_zero]

lemma twice (a : R) : (2:R) ∣ a ↔ ∀ i, (2:ℤ) ∣ a i := by
  simpa only [Nat.cast_ofNat] using dvd_iff 2 a

lemma twice_cancel {r : R} (odd : f.d%2=1)
    (h : (f.d:R) ∣ (2:R)*r) : (f.d:R) ∣ r := by
  rw [dvd_iff] at h ⊢
  intro i
  obtain ⟨k,hk⟩:= h i
  have sc:=scalar 2 r i
  simp only [Nat.cast_ofNat] at sc
  rw [sc] at hk
  have dk : (f.d:ℤ)%2=1 := by omega
  have t : ((f.d:ℤ)*k)%2=0 := by omega
  rw [Int.mul_emod,dk,one_mul,Int.emod_emod] at t
  obtain ⟨j,hj⟩:=Int.dvd_of_emod_eq_zero t
  refine ⟨j,?_⟩
  rw [hj] at hk
  linarith

lemma half_impossible (h : good f a b) (m : mass a b=2*f.d) (i : ℤ)
    (ev : (2:R) ∣ a-mon i*rev b) : False := by
  have eb : (2:R) ∣ b+mon i*rev a := by
    obtain ⟨u,v⟩:=ev
    have e:=congrArg (fun x : R => rev x) v
    simp only [map_sub,map_mul,mon_flip,double_rev,map_ofNat] at e
    refine ⟨b+mon i*rev u,?_⟩
    calc
      _ = 2*b+mon i*(rev a-mon (-i)*b) := by
        rw [mul_sub,←mul_assoc,mon_inverse]
        ring
      _ = _ := by rw [e];ring
  obtain ⟨u,hu⟩:=ev
  obtain ⟨v,hv⟩:=eb
  have gu : good f u v := by
    apply twice_cancel (f:=f) f.odd
    rw [show (2:R)*(f.X*v-f.Y*u)=f.X*(2*v)-f.Y*(2*u) by ring,←hu,←hv,
      show f.X*(b+mon i*rev a)-f.Y*(a-mon i*rev b)=
      (f.X*b-f.Y*a)+(rev a*f.X+rev b*f.Y)*mon i by ring]
    exact dvd_add h (dvd_mul_of_dvd_left (dot_dvd h) _)
  have fold : 2*gram a b=(4:R)*gram u v := by
    have z:=normProduct a b 1 (mon i)
    rw [map_one,mul_one,mon_flip,mon_inverse,one_add_one_eq_two,model,mate,mul_one,
      mul_one,mul_comm (rev b),mul_comm (rev a),hu,hv] at z
    rw [gram,gram,mul_comm (2:R),←z]
    simp only [map_mul,map_ofNat];ring
  have w:=congrArg (fun t : R => t 0) fold
  dsimp only at w
  have c (n : ℕ) (r : R) := scalar n r 0
  have c2:=c 2 (gram a b)
  have c4:=c 4 (gram u v)
  simp only [Nat.cast_ofNat] at c2 c4
  rw [c2,c4,gram_zero,gram_zero] at w
  have eq : mass u v=f.d := by omega
  have bound:=odd_mass gu (by have:=f.odd;omega)
  nlinarith [show (2:ℤ)≤f.d by have:=f.hd;omega]

lemma two_terms (h : good f a b) (m : mass a b=2*f.d)
    {l r : ℤ} (hr : l<r) (sites : ∀ j,lone a b j ↔ j=l ∨ j=r) :
    (2:R) ∣ (a+b)-(mon l+mon r) := by
  obtain ⟨ta,tb⟩:=minimal_ternary h m
  rw [twice]
  intro j
  have v:=sites j
  simp only [lone,Finsupp.mem_support_iff] at v
  change (2:ℤ) ∣ a j+b j-(atom l 1 j+atom r 1 j)
  rw [atom_at,atom_at]
  have u:=ta j
  have w:=tb j
  split <;> split <;> omega

lemma sum_cancel {x : R} {l r : ℤ} (lt : l<r)
    (d : (2:R) ∣ (mon l+mon r)*x) : (2:R) ∣ x := by
  have c:=dvd_mul_of_dvd_right d (mon (-l))
  rw [←mul_assoc,mul_add,mon_product,mon_product,neg_add_cancel,mon_zero] at c
  have t:=cancel_head (n:=2) (f:=x) (bin_starter (show 0< -l+r by omega) 1)
  simpa only [Nat.cast_ofNat] using t (by simpa only [Nat.cast_ofNat,bin,mon] using c)

theorem support_equal (h : good f a b) (m : mass a b=2*f.d) :
    a.support=b.support := by
  by_contra ne
  obtain ⟨l,r,lt,ex⟩:=at_most_two h m ne
  obtain ⟨u,hu⟩:=two_terms h m lt ex
  have hv:=congrArg (fun v : R => rev v) hu
  simp only [map_sub,map_add,map_mul,mon_flip,map_ofNat] at hv
  have c:=minimal_norm h m
  rw [Nat.cast_mul,Nat.cast_ofNat] at c
  apply half_impossible h m (l+r)
  apply sum_cancel (l:= -r) (r:= -l) (by omega)
  refine ⟨(f.d:R)-b*rev b-rev u*a+u*rev b,?_⟩
  have id : (mon (-r)+mon (-l))*mon (l+r)=mon l+mon r := by
    rw [add_mul,mon_product,mon_product,show -r+(l+r)=l by omega,show -l+(l+r)=r by omega]
  rw [mul_sub,←mul_assoc _ (mon (l+r)),id]
  calc
    _ = gram a b-2*b*rev b-
        (rev a+rev b-(mon (-l)+mon (-r)))*a+
        (a+b-(mon l+mon r))*rev b := by unfold gram;ring
    _ = _ := by rw [c,hu,hv];ring

#print axioms support_equal
end
end GolayShort
