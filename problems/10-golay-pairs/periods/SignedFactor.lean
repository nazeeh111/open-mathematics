import GolaySpectrum

/-! A projected mass-one vector gives both signed factors.
Congruences in the signed quotient are written as divisibilities
in the integral Laurent ring. -/
namespace SignedPeriod
open ShortSpectra GolayDual GolayDivision GolayShort Finset
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

variable (p : Period) {a b x : R} {d e : ℕ}

lemma short_shift {r : R} (h : ∀ j∈r.support, 0≤j ∧ j<p.k)
    {i : ℤ} (hi : 0≤i) (ik : i<p.k) :
    avg p (atom (-i) 1*r)=r i := by
  have eq (j : ℤ) : (atom (-i) 1*r) j=r (i+j) := by
    rw [AddMonoidAlgebra.single_mul_apply,neg_neg,one_mul]
  have v : narrow p (atom (-i) 1*r) := by
    intro j hj
    rw [eq]
    by_contra nz
    have :=h _ (Finsupp.mem_support_iff.mpr nz)
    omega
  rw [avg_short p v,eq,add_zero]

lemma zero_class (test : ∀ i : ℤ, 0≤i → i<p.k → avg p (atom (-i) 1*x)=0) :
    B p ∣ x := by
  obtain ⟨r,hr,u⟩:=small p.pos p.sign x
  have z : r=0 := by
    ext i
    by_cases h : i∈r.support
    · obtain ⟨hi,ik⟩:=hr i h
      have t:=avg_zero p (dvd_mul_of_dvd_right u (atom (-i) 1))
      rw [mul_sub,map_sub,short_shift p hr hi ik,test i hi ik] at t
      change r i=0
      omega
    · exact show r i=0 by simpa using h
  rw [z,sub_zero] at u
  exact u

lemma unit (r : represented x) (h : avg p x=1) : B p ∣ x-1 := by
  apply zero_class
  intro i hi ik
  rw [mul_sub,mul_one,map_sub]
  rcases eq_or_lt_of_le hi with he|ht
  · subst i
    have z : narrow p 1 := by
      intro j hj
      rw [AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply,if_neg (by omega)]
    rw [neg_zero,show atom 0 1=(1:R) by exact AddMonoidAlgebra.one_def.symm,one_mul,h,avg_short p z,
      AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply,if_pos rfl,sub_self]
  · have a:=unit_average p r h ht ik
    rw [←avg_rev p (atom i 1*x),map_mul rev,flip_atom,symmetric r] at a
    have z : narrow p (atom (-i) 1) := by
      intro j hj
      rw [atom_at,if_neg (by omega)]
    rw [a,avg_short p z,atom_at,if_neg (by omega),sub_self]

lemma scalar_unit (r : represented x) (h : avg p x=1) (m : ℕ) :
    B p ∣ (m:R)*x-(m:R) := by
  rw [show (m:R)*x-(m:R)=(m:R)*(x-1) by ring]
  exact dvd_mul_of_dvd_right (unit p r h) _

theorem paired (G : Data d e) (h : congr d G.C G.E a b)
    (m : avg p (gram a b)=(d:ℤ)) :
    B p ∣ gram a b-(d:R) ∧
    ∃ u v : R, B p ∣ gram u v-(e:R) ∧
      B p ∣ model a b u v-G.a ∧ B p ∣ mate a b u v-G.b := by
  obtain ⟨z,hz⟩:=G.scope h
  have r : represented z:=⟨d,a,b,G.pd,hz.symm⟩
  have n : avg p z=1 := by
    rw [hz,avg_nat] at m
    apply mul_left_cancel₀ (by have :=G.pd;omega : (d:ℤ)≠0)
    rw [m,mul_one]
  refine ⟨by rw [hz];exact scalar_unit p r n d,?_⟩
  obtain ⟨u,v,t⟩:=(G.first_side a b).mp h
  have co : (d:R)*rev u=G.a*rev a+G.b*rev b := by
    rw [←map_natCast rev d,←map_mul,←t.1]
    simp only [map_add,map_mul,double_rev]
  have f : model a b (rev u) (-v)=G.a*z := by
    apply scalar_cancel G.pd
    rw [model,mul_sub,mul_left_comm _ a,mul_left_comm _ (rev b),co,mul_neg,←t.2,
      mul_left_comm (d:R) G.a,←hz]
    unfold gram;ring
  have g : mate a b (rev u) (-v)=G.b*z := by
    apply scalar_cancel G.pd
    rw [mate,mul_add,mul_left_comm _ b,mul_left_comm _ (rev a),co,mul_neg,←t.2,
      mul_left_comm (d:R) G.b,←hz]
    unfold gram;ring
  have k : gram (rev u) (-v)=(e:R)*z := by
    have j:=G.pairing t t
    rw [mul_comm (rev a),mul_comm (rev b),←gram,hz,mul_left_comm (e:R) (d:R)] at j
    have use:=scalar_cancel G.pd j
    rw [use]
    simp only [gram,map_mul,map_neg,double_rev]
    calc
      _ = (G.t*rev G.t)*(u*rev u)+rev v*v := by rw [G.unit];ring
      _ = _ := by ring
  refine ⟨rev u,-v,by rw [k];exact scalar_unit p r n e,?_,?_⟩
  · rw [f,show G.a*z-G.a=G.a*(z-1) by ring]
    exact dvd_mul_of_dvd_right (unit p r n) _
  · rw [g,show G.b*z-G.b=G.b*(z-1) by ring]
    exact dvd_mul_of_dvd_right (unit p r n) _

theorem from_binary {n : ℕ} (len : n=2*d*e) (pd : 0<d) (pe : 0<e)
    {u v : Golay.Row} (hu : Golay.binary n u) (hv : Golay.binary n v)
    (hc : Golay.complementary n u v) :
    ∃ (s : ℤ) (G : Data d e), (s=1 ∨ s= -1) ∧ Endpoints n u v s G ∧
      ∀ a b : R, congr d G.C G.E a b → avg p (gram a b)=(d:ℤ) →
        B p ∣ gram a b-(d:R) ∧
        ∃ f g : R, B p ∣ gram f g-(e:R) ∧
          B p ∣ model a b f g-G.a ∧ B p ∣ mate a b f g-G.b := by
  obtain ⟨s,G,h,r⟩:=original len pd pe hu hv hc
  exact ⟨s,G,h,r,fun _ _ q m=>paired p G q m⟩

#print axioms unit
#print axioms from_binary
end
end SignedPeriod
