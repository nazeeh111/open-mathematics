import GolayLine

/-! For a short solution the reduced binary fraction has numerator
the exact binary support polynomial. Thus the isometry test recovers
the support up to translation and reversal. -/
namespace GolayNeighbour
open GolayDivision GolayShort Finset
open scoped Pointwise
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section


def reduced (p : B) := ∃ u v, p*u+flip p*v=1

lemma reduced_flip {p : B} (a : reduced p) : reduced (flip p) := by
  obtain ⟨x,y,h⟩:=a
  exact ⟨y,x,by rw [flip_twice,add_comm,h]⟩

lemma odd_red {d : ℕ} (h : d%2=1) : red (d:R)=1 := by
  have de : d=2*(d/2)+1 := by omega
  calc
    _ = red (((2*(d/2)+1:ℕ):R)) := by rw [←de]
    _ = _ := by rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
                      map_add,map_mul,red_two,zero_mul,map_one,zero_add]

lemma short_reduced {f : Frame} {a b : R} (ha : good f a b) (m : mass a b=2*f.d) :
    reduced (red a) := by
  obtain ⟨ta,tb⟩:=minimal_ternary ha m
  obtain ⟨q,hq⟩:=twice_equal ta tb (support_equal ha m)
  let p:=a-q
  have ae : a=p+q := by unfold p;ring
  have be : b=p-q := by unfold p;rw [show a-q-q=a-2*q by ring,←hq];ring
  have g:=minimal_norm ha m
  rw [Nat.cast_mul,Nat.cast_ofNat,ae,be] at g
  have k : gram p q=(f.d:R) := by
    apply mul_left_cancel₀ two_nonzero
    rw [←g];simp only [gram,map_add,map_sub];ring
  have t:=congrArg red k
  rw [gram,map_add,map_mul,map_mul,red_rev,red_rev,odd_red f.odd] at t
  refine ⟨flip (red p),red q,?_⟩
  rw [ae,map_add,map_add]
  calc
    _ = (red p * flip (red p) + red q * flip (red q))
          + (red q * flip (red p)+red q * flip (red p)) := by ring
    _ = _ := by rw [t,self_sum,add_zero]

lemma recover_factor {a b : B} (h : reduced a) {i : ℤ}
    (e : flip b*(z i*a)=b*flip a) : a ∣ b := by
  obtain ⟨u,v,q⟩:=h
  refine ⟨b*u+(flip b*z i)*v,?_⟩
  calc
    _ = b*(a*u+flip a*v) := by rw [q,mul_one]
    _ = _ := by rw [mul_add,←mul_assoc b (flip a),←e];ring

lemma recover {a b : B} (na : a≠0) (h : reduced a) (k : reduced b) {i : ℤ}
    (e : flip b*(z i*a)=b*flip a) : ∃ j, b=z j*a := by
  obtain ⟨u,hu⟩ := recover_factor h e
  have eq : flip a*(z (-i)*b)=a*flip b := by
    calc
      _ = z (-i)*(b*flip a) := by ring
      _ = _ := by rw [←e,mul_left_comm (z (-i)),z_cancel,mul_comm]
  obtain ⟨v,hv⟩ := recover_factor k eq
  have unit : u*v=1 := by
    apply mul_left_cancel₀ na
    rw [←mul_assoc,←hu,←hv,mul_one]
  obtain ⟨j,s,t,ne⟩:=GolaySkew.unit_site (isUnit_of_mul_eq_one u v unit)
  exact ⟨j,by rw [hu,mul_comm,t,bit _ ne];rfl⟩

def sameShape (p q : B) := ∃ i, q=z i*p ∨ q=z i*flip p

lemma relates {p q : B} (hp : p≠0) (hq : q≠0) (a : reduced p) (b : reduced q) :
    (fromSupport p hp).isometric (fromSupport q hq) ↔ sameShape p q := by
  rw [Line.classification]
  constructor
  · rintro ⟨i,e|e⟩
    · obtain ⟨j,t⟩:=recover hp a b (i:=i) e
      exact ⟨j,Or.inl t⟩
    · have t : flip q*(z i*(flip p))=q*flip (flip p) := by
        rw [flip_twice];exact e
      obtain ⟨j,v⟩:=recover (flip_nz hp) (reduced_flip a) b t
      exact ⟨j,Or.inr v⟩
  · rintro ⟨i,e|e⟩
    · refine ⟨i+i,Or.inl ?_⟩
      change flip q*(z (i+i)*p)=q*flip p
      rw [e,map_mul,flip_z]
      calc
        _ = (z (-i)*z (i+i))*(flip p*p) := by ring
        _ = _ := by rw [z_mul,show -i+(i+i)=i by omega];ring
    · refine ⟨i+i,Or.inr ?_⟩
      change flip q*(z (i+i)*flip p)=q*p
      rw [e,map_mul,flip_z,flip_twice]
      calc
        _ = (z (-i)*z (i+i))*(p*flip p) := by ring
        _ = _ := by rw [z_mul,show -i+(i+i)=i by omega];ring

theorem support_invariant {f g : Frame} {a b c d : R}
    (ha : good f a b) (m : mass a b=2*f.d)
    (hc : good g c d) (n : mass c d=2*g.d) :
    (associated ha m).isometric (associated hc n) ↔ sameShape (red a) (red c) :=
  relates _ _ (short_reduced ha m) (short_reduced hc n)

lemma nonsplit {f : Frame} {a b : R} (ha : good f a b) (m : mass a b=2*f.d) :
    ¬(associated ha m).basic := by
  rintro ⟨i,e⟩
  change red a=z i*flip (red a) at e
  obtain ⟨u,v,k⟩:=short_reduced ha m
  have un : IsUnit (flip (red a)) := by
    refine isUnit_of_mul_eq_one _ (z i*u+v) ?_
    calc
      _ = (z i*flip (red a))*u+flip (red a)*v := by ring
      _ = _ := by rw [←e,k]
  obtain ⟨j,c,hc,ne⟩:=GolaySkew.unit_site un
  have s : red a=z (-j) := by
    rw [←flip_twice (red a),hc,bit c ne]
    exact flip_z j
  obtain ⟨ta,tb⟩:=minimal_ternary ha m
  have t:=red_support ta
  rw [s,z] at t
  have eq := support_equal ha m
  rw [mass,energy_sign ta,energy_sign tb,←eq,←t] at m
  have w : (AddMonoidAlgebra.single (-j) (1:ZMod 2)).support = ({-j} : Finset ℤ) :=
    by
      ext i
      rw [Finsupp.mem_support_iff,AddMonoidAlgebra.single_apply,mem_singleton]
      by_cases h : -j=i
      · rw [if_pos h];simp [h]
      · rw [if_neg h];simp [Ne.symm h]
  rw [w,card_singleton] at m
  have:=f.hd
  omega

#print axioms support_invariant
#print axioms nonsplit

end
end GolayNeighbour
