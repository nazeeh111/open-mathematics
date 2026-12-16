import Duality

/-! A mass-one vector is equivalent to an integral factor of the
disjoint split. This includes even divisors. -/
namespace GolayDual
open GolayDivision GolayShort Finset
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

namespace Data
variable {d e : ℕ} (G : Data d e)

lemma scope {c h : R} (u : congr d G.C G.E c h) :
    (d:R)∣gram c h := by
  obtain ⟨x,y,hx,hy⟩:=(G.first_side c h).mp u
  have p : (d:R) ∣ G.a * gram c h := by
    refine ⟨rev x*c+y*rev h,?_⟩
    have z : (d:R)*rev x=rev (rev G.a*c+rev G.b*h) := by rw [hx,map_mul,map_natCast]
    rw [mul_add,←mul_assoc (d:R),z,←mul_assoc (d:R),←hy]
    simp only [gram,map_mul,map_add,double_rev];ring
  have q : (d:R) ∣ G.b * gram c h := by
    refine ⟨rev x*h-y*rev c,?_⟩
    have z : (d:R)*rev x=rev (rev G.a*c+rev G.b*h) := by rw [hx,map_mul,map_natCast]
    rw [mul_sub,←mul_assoc (d:R),z,←mul_assoc (d:R),←hy]
    simp only [gram,map_mul,map_add,double_rev];ring
  apply cancel_head G.fst
  rw [add_mul];exact dvd_add p q

lemma mass_one {c h : R} (u : congr d G.C G.E c h) (m : mass c h=(d:ℤ)) :
    gram c h=(d:R) := by
  have pos (i : ℤ) (hi : 0<i) : gram c h i=0 := by
    by_contra ni
    have ne : (gram c h).support.Nonempty:=⟨i,Finsupp.mem_support_iff.mpr ni⟩
    let k:=(gram c h).support.max' ne
    have hk : 0<k := lt_of_lt_of_le hi (le_max' _ _ (Finsupp.mem_support_iff.mpr ni))
    have nz : gram c h k ≠ 0 := Finsupp.mem_support_iff.mp (max'_mem _ ne)
    have top (j : ℤ) (l : k<j) : gram c h j=0 := by
      by_contra bad
      exact not_le.mpr l (le_max' _ _ (Finsupp.mem_support_iff.mpr bad))
    obtain ⟨v,hv⟩ := (dvd_iff d _).mp (G.scope u) k
    have nv : v≠0 := by intro b; rw [b,mul_zero] at hv; contradiction
    have pd : (0:ℤ)<d := by have:=G.pd;omega
    obtain ⟨s,hs,low⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ mass c h ≤ 2*(s*gram c h k) := by
      rcases lt_or_gt_of_ne nv with l|g
      · refine ⟨-1,Or.inr rfl,?_⟩
        rw [m,hv];nlinarith [mul_nonneg pd.le (show 0≤ -v-1 by omega)]
      · refine ⟨1,Or.inl rfl,?_⟩
        rw [m,hv];nlinarith [mul_nonneg pd.le (show 0≤ v-1 by omega)]
    obtain ⟨⟨p,r⟩,⟨q,t⟩⟩:=zero_fold hk hs top low
    have w:=quotient_mass hk hs top r t
    have j : congr d G.C G.E p q := by
      apply cancel_head (bin_starter hk s)
      rw [show bin k s * (G.C*q-G.E*p)=G.C*h-G.E*c by rw [r,t];ring]
      exact u
    obtain ⟨a,ha⟩:=(dvd_iff d _).mp (G.scope j) 0
    rw [gram_zero] at ha
    rcases le_or_gt a 0 with l|l
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos pd.le l]
    · nlinarith [mul_nonneg pd.le (show 0≤a-1 by omega)]
  ext i
  rw [AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_apply]
  rcases lt_trichotomy i 0 with neg|z|p
  · rw [←gram_flip,pos (-i) (by omega),if_neg (by omega)]
  · subst i;rw [gram_zero,m,if_pos rfl]
  · rw [pos i p,if_neg (by omega)]

theorem factor (c h : R) :
    (congr d G.C G.E c h ∧ mass c h=(d:ℤ)) ↔
      gram c h=(d:R) ∧ ∃ x y : R,
      G.a=model c h x y ∧ G.b=mate c h x y ∧ gram x y=(e:R) := by
  constructor
  · rintro ⟨u,m⟩
    have r:=G.mass_one u m
    obtain ⟨x,y,hx,hy⟩:=(G.first_side c h).mp u
    have co : (d:R)*rev x=G.a*rev c+G.b*rev h := by
      rw [←map_natCast rev d,←map_mul,←hx]
      simp only [map_add,map_mul,double_rev]
    have a : G.a=model c h (rev x) (-y) := by
      apply scalar_cancel G.pd
      rw [model,mul_sub,mul_left_comm _ c,mul_left_comm _ (rev h),co,mul_neg,←hy,←r]
      unfold gram;ring
    have b : G.b=mate c h (rev x) (-y) := by
      apply scalar_cancel G.pd
      rw [mate,mul_add,mul_left_comm _ h,mul_left_comm _ (rev c),co,mul_neg,←hy,←r]
      unfold gram;ring
    refine ⟨r,rev x,-y,a,b,?_⟩
    have t : gram (model c h (rev x) (-y)) (mate c h (rev x) (-y)) =
        gram c h*gram (rev x) (-y) := normProduct c h _ _
    rw [←a,←b,r,G.g] at t
    exact scalar_cancel G.pd t.symm
  · rintro ⟨r,x,y,hx,hy,_⟩
    constructor
    · apply (G.first_side c h).mpr
      refine ⟨rev x,-y,?_,?_⟩
      · rw [hx,hy,←r];simp only [gram,model,mate,map_add,map_sub,map_mul,double_rev];ring
      · rw [hx,hy,←r];unfold gram model mate;ring
    · rw [←gram_zero,r,AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_apply,if_pos rfl]

end Data
#print axioms Data.mass_one
#print axioms Data.factor
end
end GolayDual
