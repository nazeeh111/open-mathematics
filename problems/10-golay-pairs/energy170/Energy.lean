import Duality

/-! For a disjoint-row congruence the energy-ten branch consists
of weight-ten complementary columns or gives a strictly shorter
energy-five solution. Only integrality of the determinant data
and a unit leading coefficient are needed. -/
namespace GolayDual
open GolayDivision GolayShort Finset
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

variable {d : ℕ} {C E a b : R}

lemma norm_multiple (hc : starter C) (hn : (d:R)∣gram C E)
    (h : congr d C E a b) : (d:R)∣gram a b := by
  have j : (d:R) ∣ rev C*a+rev E*b := by
    apply cancel_head hc
    rw [show C*(rev C*a+rev E*b)=gram C E*a+rev E*(C*b-E*a) by unfold gram;ring]
    exact dvd_add (dvd_mul_of_dvd_left hn _) (dvd_mul_of_dvd_right h _)
  have q : (d:R)∣rev a*C+rev b*E := by
    have e:=map_dvd rev j
    rw [map_natCast,map_add,map_mul,map_mul,double_rev,double_rev] at e
    rw [mul_comm (rev a),mul_comm (rev b)]
    exact e
  apply cancel_head hc
  rw [show C*gram a b=(rev a*C+rev b*E)*a+rev b*(C*b-E*a) by unfold gram;ring]
  exact dvd_add (dvd_mul_of_dvd_left q _) (dvd_mul_of_dvd_right h _)

theorem two_or_one (pos : 0<d) (hc : starter C) (hn : (d:R)∣gram C E)
    (h : congr d C E a b) (m : mass a b=2*(d:ℤ)) :
    gram a b = ((2*d:ℕ):R) ∨ ∃ u v, congr d C E u v ∧ mass u v=(d:ℤ) := by
  by_cases z : ∀ i : ℤ, 0<i → gram a b i=0
  · left
    ext i
    rw [AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_apply]
    rcases lt_trichotomy i 0 with neg|q|p
    · rw [←gram_flip,z (-i) (by omega),if_neg (by omega)]
    · subst i; rw [gram_zero,m,if_pos rfl,Nat.cast_mul,Nat.cast_ofNat]
    · rw [z i p,if_neg (by omega)]
  right
  push_neg at z
  obtain ⟨i,hi,ni⟩:=z
  have ne : (gram a b).support.Nonempty:=⟨i,Finsupp.mem_support_iff.mpr ni⟩
  let k:=(gram a b).support.max' ne
  have hk : 0<k := lt_of_lt_of_le hi (le_max' _ _ (Finsupp.mem_support_iff.mpr ni))
  have nz : gram a b k ≠ 0 := Finsupp.mem_support_iff.mp (max'_mem _ ne)
  have top (j : ℤ) (l : k<j) : gram a b j=0 := by
    by_contra bad
    exact not_le.mpr l (le_max' _ _ (Finsupp.mem_support_iff.mpr bad))
  obtain ⟨v,hv⟩ := (dvd_iff d _).mp (norm_multiple hc hn h) k
  have nv : v≠0 := by intro e; rw [e,mul_zero] at hv; contradiction
  have pd : (0:ℤ)<d := by omega
  obtain ⟨s,hs,low⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ mass a b ≤ 2*(s*gram a b k) := by
    rcases lt_or_gt_of_ne nv with l|g
    · refine ⟨-1,Or.inr rfl,?_⟩
      rw [m,hv]
      nlinarith [mul_nonneg pd.le (show 0≤ -v-1 by omega)]
    · refine ⟨1,Or.inl rfl,?_⟩
      rw [m,hv]
      nlinarith [mul_nonneg pd.le (show 0≤ v-1 by omega)]
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩⟩:=zero_fold hk hs top low
  have e:=quotient_mass hk hs top hu hw
  refine ⟨u,w,?_,by omega⟩
  apply cancel_head (bin_starter hk s)
  rw [show bin k s * (C*w-E*u)=C*b-E*a by rw [hu,hw];ring]
  exact h

theorem ten_or_five (hc : starter C) (hn : gram C E=((170:ℕ):R))
    (h : congr 5 C E a b) (m : mass a b=10) :
    gram a b=((10:ℕ):R) ∨ ∃ u v, congr 5 C E u v ∧ mass u v=5 := by
  have d : ((5:ℕ):R)∣gram C E := by
    rw [hn]
    exact ⟨((34:ℕ):R),by rw [←Nat.cast_mul]⟩
  exact two_or_one (by decide) hc d h m

#print axioms two_or_one
#print axioms ten_or_five
end
end GolayDual
