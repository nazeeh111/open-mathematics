import Isometry

/-! From the original ordinary lag equations, an energy-2d solution
identifies all solutions of the congruence with a binary line lattice.
The map on the right is written as twice the resulting column, so no
inversion in the integral Laurent ring is implicit. -/
namespace GolayNeighbour
open GolayDivision GolayShort Finset
open scoped Pointwise
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section


variable {f : Frame} {a b u v x y : R}

lemma red_support (ta : ternary a) : (red a).support=a.support := by
  ext i
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,red_at,
    ne_eq,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := ta i
  omega

lemma red_same (ta : ternary a) (tb : ternary b) (h : a.support=b.support) :
    red a=red b := by
  rw [←sub_eq_zero,←map_sub]
  exact (red_zero _).mpr (twice_equal ta tb h)

lemma short_bits (ha : good f a b) (m : mass a b=2*f.d) :
    red a ≠ 0 ∧ red a=red b := by
  obtain ⟨ta,tb⟩:=minimal_ternary ha m
  have se:=support_equal ha m
  refine ⟨?_,red_same ta tb se⟩
  intro z
  have s:=red_support ta
  rw [z,Finsupp.support_zero] at s
  rw [mass,energy_sign ta,energy_sign tb,←se,←s,card_empty] at m
  have:=f.positive
  omega

def fromSupport (p : B) (h : p ≠ 0) : Line :=
  ⟨flip p,p,flip_nz h,h,by rw [flip_twice,mul_comm]⟩

def associated (ha : good f a b) (m : mass a b=2*f.d) : Line :=
  fromSupport (red a) (short_bits ha m).1

lemma half_test (ha : good f a b) (m : mass a b=2*f.d) :
    (associated ha m).lat x y ↔
      (2:R) ∣ model a b x y ∧ (2:R) ∣ mate a b x y := by
  have h := (short_bits ha m).2
  change flip (red a)*red y=red a*red x ↔ _
  rw [←red_zero,←red_zero,model,mate,map_sub,map_add,map_mul,map_mul,
    map_mul,map_mul,red_rev,red_rev,←h,sub_eq_zero,sum_eq,and_self,eq_comm]

lemma undo_two (h : (f.d:R) ∣ 2*x) : (f.d:R) ∣ x := by
  obtain ⟨q,hq⟩:=h
  have dvd : (2:R) ∣ q := by
    rw [twice]
    intro i
    have t:=congrArg (fun w : R => w i) hq
    change (((2:ℕ):R)*x) i = ((f.d:R)*q) i at t
    rw [scalar,scalar] at t
    have p:=congrArg (fun e : ℤ => e%2) t
    change (2*x i)%2=((f.d:ℤ)*q i)%2 at p
    rw [Int.mul_emod (f.d:ℤ),show (f.d:ℤ)%2=1 by have:=f.odd;omega] at p
    omega
  obtain ⟨v,hv⟩:=dvd
  exact ⟨v,mul_left_cancel₀ two_nonzero (by rw [hq,hv,mul_left_comm])⟩

lemma perp_good (ha : good f a b) : good f (-rev b) (rev a) := by
  have t:=dot_dvd ha
  unfold good
  rw [show f.X*rev a-f.Y*(-rev b)=rev a*f.X+rev b*f.Y by ring]
  exact t

lemma lin_good (ha : good f a b) (x y : R) :
    good f (model a b x y) (mate a b x y) := by
  have t:=perp_good ha
  unfold good at ha t ⊢
  rw [show f.X*mate a b x y-f.Y*model a b x y=
      (f.X*b-f.Y*a)*x+(f.X*rev a-f.Y*(-rev b))*y by unfold model mate;ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left t _)

def link (a b x y u v : R) :=
  model a b x y=2*u ∧ mate a b x y=2*v

lemma half_inverse (ha : good f a b) (m : mass a b=2*f.d)
    (e : link a b x y u v) :
    rev a*u+rev b*v=(f.d:R)*x ∧ a*v-b*u=(f.d:R)*y := by
  have g:=minimal_norm ha m
  rw [Nat.cast_mul,Nat.cast_ofNat] at g
  constructor
  · apply mul_left_cancel₀ two_nonzero
    rw [mul_add,mul_left_comm 2 (rev a),mul_left_comm 2 (rev b),←e.1,←e.2,
      ←mul_assoc 2,←g]
    unfold model mate gram;ring
  · apply mul_left_cancel₀ two_nonzero
    rw [mul_sub,mul_left_comm 2 a,mul_left_comm 2 b,←e.1,←e.2,←mul_assoc 2,←g]
    unfold model mate gram;ring

theorem to_line (ha : good f a b) (m : mass a b=2*f.d) :
    good f u v ↔ ∃ x y, (associated ha m).lat x y ∧ link a b x y u v := by
  constructor
  · intro h
    obtain ⟨x,hx⟩:=gram_dvd ha h
    obtain ⟨y,hy⟩:=cross_dvd ha h
    have g:=minimal_norm ha m
    rw [Nat.cast_mul,Nat.cast_ofNat] at g
    have hp : 0<f.d := by have:=f.hd;omega
    have iso : link a b x y u v := by
      constructor
      · apply scalar_cancel hp
        unfold model
        rw [mul_sub,mul_left_comm _ a,mul_left_comm _ (rev b),←hx,←hy,
          mul_left_comm (f.d:R) 2,←mul_assoc 2,←g]
        unfold gram;ring
      · apply scalar_cancel hp
        unfold mate
        rw [mul_add,mul_left_comm _ b,mul_left_comm _ (rev a),←hx,←hy,
          mul_left_comm (f.d:R) 2,←mul_assoc 2,←g]
        unfold gram;ring
    exact ⟨x,y,(half_test ha m).mpr ⟨⟨u,iso.1⟩,⟨v,iso.2⟩⟩,iso⟩
  · rintro ⟨x,y,_,e⟩
    apply undo_two (f:=f)
    have t:=lin_good ha x y
    unfold good at t
    rw [e.1,e.2] at t
    rw [show 2*(f.X*v-f.Y*u)=f.X*(2*v)-f.Y*(2*u) by ring]
    exact t

theorem from_line (ha : good f a b) (m : mass a b=2*f.d) :
    (associated ha m).lat x y ↔ ∃ u v, good f u v ∧ link a b x y u v := by
  constructor
  · intro h
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := (half_test ha m).mp h
    exact ⟨u,v,(to_line ha m).mpr ⟨x,y,h,hu,hv⟩,hu,hv⟩
  · rintro ⟨u,v,_,e⟩
    exact (half_test ha m).mpr ⟨⟨u,e.1⟩,⟨v,e.2⟩⟩

theorem link_pairing (ha : good f a b) (m : mass a b=2*f.d)
    {p q r s : R} (h : link a b x y u v) (k : link a b p q r s) :
    2*(rev u*r+rev v*s) = (f.d:R)*(rev x*p+rev y*q) := by
  obtain ⟨e,e'⟩:=half_inverse ha m k
  calc
    _ = rev (2*u)*r + rev (2*v)*s := by simp only [map_mul,map_ofNat];ring
    _ = rev x*(rev a*r+rev b*s)+rev y*(a*s-b*r) := by
      rw [←h.1,←h.2]
      simp only [model,mate,map_sub,map_mul,map_add,double_rev]
      ring
    _ = _ := by rw [e,e'];ring

theorem link_unique (ha : good f a b) (m : mass a b=2*f.d)
    {p q : R} (h : link a b x y u v) (k : link a b p q u v) :
    x=p ∧ y=q := by
  obtain ⟨e,e'⟩:=half_inverse ha m h
  obtain ⟨r,r'⟩:=half_inverse ha m k
  have hp : 0<f.d := by have:=f.hd;omega
  exact ⟨scalar_cancel hp (e.symm.trans r),scalar_cancel hp (e'.symm.trans r')⟩

#print axioms to_line
#print axioms from_line
#print axioms link_pairing
#print axioms link_unique

end
end GolayNeighbour
