import Factor

/-! Every short solution is in one orbit. No additional assumptions on
the lengths, coefficients or irreducible factors are used. -/
namespace GolayShort
open GolayDivision Finset
open scoped Pointwise
set_option maxHeartbeats 3500000
set_option Elab.async false
noncomputable section


variable {f : Frame} {a b u v c e : R}

lemma unit_row {x : R} (h : x.support.card=1) (t : ternary x) :
    ∃ i s : ℤ, (s=1 ∨ s= -1) ∧ x=atom i s := by
  obtain ⟨i,hi⟩:=Finset.card_eq_one.mp h
  refine ⟨i,x i,occupied_sign t (by rw [hi];simp),?_⟩
  ext j
  rw [atom_at]
  by_cases eq : i=j
  · subst j; simp
  · rw [if_neg eq]
    exact Finsupp.not_mem_support_iff.mp (by rw [hi,Finset.mem_singleton];exact Ne.symm eq)

lemma one_pair (m : gram c e=1) :
    ∃ i s : ℤ, (s=1 ∨ s= -1) ∧
    ((c=atom i s ∧ e=0) ∨ (c=0 ∧ e=atom i s)) := by
  have k:=congrArg (fun t : R => t 0) m
  dsimp only at k
  rw [gram_zero,AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply,if_pos rfl] at k
  unfold mass at k
  by_cases hc : c.support.card=0
  · have z : c=0 := Finsupp.support_eq_empty.mp (card_eq_zero.mp hc)
    subst c
    rw [show energy 0=0 by simp [energy],zero_add] at k
    have ce:=card_energy e
    have ne : e.support.card≠0 := by
      intro h
      have y : e=0:=Finsupp.support_eq_empty.mp (card_eq_zero.mp h)
      simp [y,energy] at k
    obtain ⟨i,s,sg,t⟩:=unit_row (show e.support.card=1 by omega) (sign_energy (by omega))
    exact ⟨i,s,sg,Or.inr ⟨rfl,t⟩⟩
  · have ce:=card_energy e
    have cc:=card_energy c
    have z : e=0:= Finsupp.support_eq_empty.mp (card_eq_zero.mp (by omega))
    obtain ⟨i,s,sg,t⟩:=unit_row (show c.support.card=1 by omega) (sign_energy (by omega))
    exact ⟨i,s,sg,Or.inl ⟨t,z⟩⟩

def related (a b u v : R) :=
  ∃ i s : ℤ, (s=1 ∨ s= -1) ∧
    ((u=a*atom i s ∧ v=b*atom i s) ∨
      (u= -(rev b*atom i s) ∧ v=rev a*atom i s))

lemma unit_power (i s : ℤ) (sg : s=1 ∨ s= -1) :
    atom i s*rev (atom i s)=1 := by
  rw [flip_atom,AddMonoidAlgebra.single_mul_single,add_neg_cancel,
    show s*s=1 by rcases sg with rfl|rfl <;> decide,←AddMonoidAlgebra.one_def]

theorem orbit (h : good f a b) (m : mass a b=2*f.d) :
    (good f u v ∧ mass u v=2*f.d) ↔ related a b u v := by
  constructor
  · rintro ⟨k,l⟩
    obtain ⟨tu,tv⟩:=minimal_ternary k l
    obtain ⟨c,e,us,vs⟩:=divide_short h m k tu tv (support_equal k l)
    have p : gram (model a b c e) (mate a b c e)=gram a b*gram c e :=
      normProduct a b c e
    rw [←us,←vs,minimal_norm h m,minimal_norm k l] at p
    have ce : gram c e=1 := scalar_cancel f.shorter (by rw [mul_one,←p])
    obtain ⟨i,s,sg,r⟩:=one_pair ce
    refine ⟨i,s,sg,?_⟩
    rcases r with r|r
    · left; simp [us,vs,r.1,r.2,model,mate]
    · right; simp [us,vs,r.1,r.2,model,mate]
  · rintro ⟨i,s,sg,r⟩
    have g:=minimal_norm h m
    have implied (e : gram u v=((2*f.d:ℕ):R)) : mass u v=2*f.d := by
      rw [←gram_zero,e,AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_apply,
        if_pos rfl,Nat.cast_mul,Nat.cast_ofNat]
    rcases r with ⟨us,vs⟩|⟨us,vs⟩
    · constructor
      · unfold good;rw [us,vs,show f.X*(b*atom i s)-f.Y*(a*atom i s)=
          (f.X*b-f.Y*a)*atom i s by ring]
        exact dvd_mul_of_dvd_left h _
      · apply implied
        rw [us,vs,←g]
        calc
          _ = gram a b*(atom i s*rev (atom i s)) := by
            simp only [gram,map_mul];ring
          _ = _ := by rw [unit_power i s sg,mul_one]
    · constructor
      · unfold good;rw [us,vs,show f.X*(rev a*atom i s)-f.Y*(-(rev b*atom i s))=
          (rev a*f.X+rev b*f.Y)*atom i s by ring]
        exact dvd_mul_of_dvd_left (dot_dvd h) _
      · apply implied
        rw [us,vs,←g]
        calc
          _ = gram a b*(atom i s*rev (atom i s)) := by
            simp only [gram,map_mul,map_neg,double_rev];ring
          _ = _ := by rw [unit_power i s sg,mul_one]

lemma attain_odd (f : Frame) :
    good f (f.d:R) 0 ∧ mass (f.d:R) 0=(f.d:ℤ)^2 ∧ mass (f.d:R) 0%2=1 := by
  have w : mass (f.d:R) 0=(f.d:ℤ)^2 := by
    rw [mass,show energy 0=0 by simp [energy],add_zero,energy,
      map_natCast rev,scalar,AddMonoidAlgebra.natCast_def,
      AddMonoidAlgebra.single_apply,if_pos rfl,sq]
  refine ⟨⟨-f.Y,by ring⟩,w,?_⟩
  rw [w,sq,Int.mul_emod,show (f.d:ℤ)%2=1 by have:=f.odd;omega]
  decide

theorem dichotomy (h : good f a b) (pos : 0<mass a b) :
    mass a b=2*f.d ∨ min (4*(f.d:ℤ)) ((f.d:ℤ)^2)≤mass a b := by
  by_cases odd : mass a b%2=1
  · exact Or.inr (le_trans (min_le_right _ _) (odd_mass h odd))
  obtain ⟨j,e⟩:=mass_dvd h
  have dj : 0<j := by
    by_contra bad
    have:=mul_nonpos_of_nonneg_of_nonpos f.positive.le (show j≤0 by omega)
    omega
  have p : ((f.d:ℤ)*j)%2=0 := by omega
  rw [Int.mul_emod,show (f.d:ℤ)%2=1 by have:=f.odd;omega,one_mul,Int.emod_emod] at p
  by_cases z : j=2
  · left;rw [e,z,mul_comm]
  · right
    apply le_trans (min_le_left _ _)
    nlinarith [mul_nonneg f.positive.le (show 0≤j-4 by omega)]

#print axioms orbit
#print axioms attain_odd
#print axioms dichotomy
end
end GolayShort
