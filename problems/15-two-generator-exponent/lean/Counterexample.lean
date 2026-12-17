import CertificateReplay
import Fivefold
import ExponentObstruction

/-!
The explicit finite group and the counterexample to Kourovka 20.49.
The proof here only needs the two elementary prime-order lemmas from
ExponentObstruction. No identification with an alternating group occurs.
-/
namespace Kourovka2049

open AffineVoltage AffineRank PlaneReduction ExponentObstruction
open BitColumns (potential valid_at)
open BitColumns.Example (witness replay)

noncomputable section

def p (q g : Q) : ZMod 4 := potential witness (rotate q) (k q * g)

abbrev E := ↥(generated c b)

theorem certificate : Valid c b p where
  gradient q hq g j := by
    have a := rotate_admissible q hq
    have v := valid_at witness replay (rotate q) a (rotate_mem q hq) (k q * g)
    rw [←cost_rotate, cost_table _ _ _ a.1, v.1 j, mul_assoc]
    rfl
  orbit q hq g := by
    have a := rotate_admissible q hq
    have v := valid_at witness replay (rotate q) a (rotate_mem q hq) (k q * g)
    rw [p, p, ←rotate_mul, v.2]

def π : E →* Q := Bundle.proj.comp (generated c b).subtype
def lift (j : Fin 3) : E := ⟨generator c b j, Subgroup.subset_closure ⟨j,rfl⟩⟩

@[simp] theorem project (j : Fin 3) : π (lift j) = letter j := rfl

theorem three_generators :
    Subgroup.closure ({lift 0,lift 1,lift 2} : Set E) = ⊤ := by
  let D := Subgroup.closure ({lift 0,lift 1,lift 2} : Set E)
  have inside : generated c b ≤ D.map (generated c b).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨lift j,Subgroup.subset_closure ?_,rfl⟩
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with hj|hj|hj <;> simp [hj]
  apply top_le_iff.mp
  intro y _
  obtain ⟨x,hx,he⟩ := inside y.property
  have h : x = y := Subtype.ext he
  exact h ▸ hx

theorem kernel_eight (x : E) (hx : x ∈ π.ker) : x^8 = 1 := by
  have hb : x.val.base = 1 := hx
  apply Subtype.ext
  change x.val^8 = 1
  apply Bundle.ext
  · rw [Bundle.base_pow,hb,one_pow,Bundle.base_one]
  · funext g
    rw [Bundle.fiber_pow _ hb]
    exact label_eighth_power _

theorem kill_bad (x : E) (hx : admissible (π x)) : x^8 = 1 :=
  Subtype.ext (bad_eighth certificate x.val x.property hx)

theorem good_bound (x : E) (hx : good (π x)) : x^16 = 1 := by
  rw [show (16 : ℕ)=2*8 by decide,pow_mul]
  apply kernel_eight
  rw [MonoidHom.mem_ker,map_pow]
  exact sl_one_square _ hx.1

private theorem x_square : (letter 0)^2 = 1 := sl_one_square _ rfl
private theorem x_good : good (letter 0) := ⟨rfl,by decide +kernel⟩

private theorem target :
    twice (weight (generator c b 0) (letter 0) 1) = 4 := by
  unfold weight
  simp only [x_square,mul_one,one_mul]
  decide +kernel

private theorem target_parity :
    parity (generator c b 0) (letter 0) 1 = 0 := by
  unfold parity
  simp only [x_square,mul_one,one_mul]
  funext i
  exact (by decide : ∀ z : ZMod 2, z+z = 0)
    (((generator c b 0).fiber 1).bits i + ((generator c b 0).fiber (letter 0)).bits i)

theorem survives : (lift 0)^8 ≠ 1 := by
  intro hx
  let x := generator c b 0
  have h : x^8 = 1 := congrArg Subtype.val hx
  have f := congrArg (fun z : W b => z.fiber 1) h
  have h4 : (x^4).base = 1 := by
    rw [Bundle.base_pow]
    change (letter 0)^4 = 1
    rw [show (4 : ℕ)=2*2 by decide,pow_mul,x_square,one_pow]
  have eq : 1*x.base = letter 0 * 1 := by rw [one_mul,mul_one]; rfl
  change (x^8).fiber 1 = (1 : W b).fiber 1 at f
  rw [show (8 : ℕ)=4*2 by decide,pow_mul,Bundle.fiber_pow _ h4,
    fourth_square x (letter 0) 1 eq] at f
  unfold x at f
  simp only [target_parity,map_zero,AddMonoidHom.zero_apply,
    show pairCost 0 = 0 by rfl,add_zero,target] at f
  have ne : (4 : ZMod 8) ≠ 0 := by decide
  exact ne (congrArg Label.scalar f)

theorem order_sixteen : orderOf (lift 0) = 16 := by
  change orderOf (lift 0) = 2^(3+1)
  exact orderOf_eq_prime_pow survives (good_bound _ x_good)

theorem order_three : orderOf (π (lift 1)) = 3 := by
  rw [project]
  apply orderOf_eq_prime
  · apply q_ext <;> decide +kernel
  · intro h
    exact (by decide +kernel : sl (letter 1) ≠ oneMat) (congrArg sl h)

theorem order_five : orderOf (π (lift 2)) = 5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [project]
  apply orderOf_eq_prime
  · apply q_ext <;> decide +kernel
  · intro h
    exact (by decide +kernel : sl (letter 2) ≠ oneMat) (congrArg sl h)

theorem exponent : Monoid.exponent E = 240 := by
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    rw [show (240 : ℕ)=15*16 by decide,pow_mul]
    by_cases h : good (π (x^15))
    · exact good_bound _ h
    · have small : (π (x^15))^4 = 1 := by
        rw [map_pow, ←pow_mul]
        exact pow_sixty _
      rw [show (16 : ℕ)=8*2 by decide,pow_mul,kill_bad _ ⟨small,h⟩,one_pow]
  · have div (j : Fin 3) : orderOf (π (lift j)) ∣ Monoid.exponent E :=
      dvd_trans (orderOf_map_dvd _ _) (Monoid.order_dvd_exponent _)
    have d16 := Monoid.order_dvd_exponent (lift 0)
    have d3 := div 1
    have d5 := div 2
    rw [order_sixteen] at d16
    rw [order_three] at d3
    rw [order_five] at d5
    change Nat.lcm 16 (Nat.lcm 3 5) ∣ Monoid.exponent E
    exact Nat.lcm_dvd d16 (Nat.lcm_dvd d3 d5)

theorem pair_strict (x y : E) :
    Monoid.exponent (Subgroup.closure ({x,y} : Set E)) < 240 := by
  let H := Subgroup.closure ({x,y} : Set E)
  have div := Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective
  rw [exponent] at div
  apply lt_of_le_of_ne (Nat.le_of_dvd (by decide) div)
  intro full
  obtain ⟨⟨a,ha⟩,⟨d,hd⟩,⟨e,he⟩⟩ := orders_of_exponent_240 H full
  have oa : orderOf (a : E) = 16 := by simpa using ha
  have od : orderOf (d : E) = 3 := by simpa using hd
  have oe : orderOf (e : E) = 5 := by simpa using he
  have cover : H.map π = Subgroup.closure ({π x,π y} : Set Q) := by
    unfold H
    rw [MonoidHom.map_closure,Set.image_pair]
  have ga : good (π a) := by
    by_contra hg
    have d16 := orderOf_map_dvd π (a : E)
    rw [oa] at d16
    have q4 : (π a)^4 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp
        (Nat.dvd_gcd d16 (orderOf_dvd_of_pow_eq_one (pow_sixty _)))
    have bad := orderOf_dvd_of_pow_eq_one (kill_bad a ⟨q4,hg⟩)
    rw [oa] at bad
    exact (by decide : ¬16 ∣ 8) bad
  apply no_mixed_pair (π x) (π y)
  · rw [←cover]
    exact ⟨π a,⟨a,a.property,rfl⟩,ga⟩
  · rw [←cover]
    exact ⟨π d,⟨d,d.property,rfl⟩,prime_order_in_image π 8 kernel_eight d (by decide) od (by decide)⟩
  · rw [←cover]
    exact ⟨π e,⟨e,e.property,rfl⟩,prime_order_in_image π 8 kernel_eight e (by decide) oe (by decide)⟩

/-- The same strict bound if the generators are given internally in H. -/
theorem internal_pair_bound (H : Subgroup E) (x y : H)
    (gen : Subgroup.closure ({x,y} : Set H) = ⊤) :
    Monoid.exponent H < Monoid.exponent E := by
  have e := congrArg (Subgroup.map H.subtype) gen
  rw [MonoidHom.map_closure, Set.image_pair, ←MonoidHom.range_eq_map, Subgroup.range_subtype] at e
  have hp := pair_strict (H.subtype x) (H.subtype y)
  rw [e] at hp
  rw [exponent]
  exact hp

/-- The finite example is generated by three elements. Every pair,
including pairs containing the identity and repeated elements, fails. -/
theorem headline : Finite E ∧ Monoid.exponent E = 240 ∧
    (∃ x y z : E, Subgroup.closure ({x,y,z} : Set E) = ⊤) ∧
    ∀ u v : E, Monoid.exponent (Subgroup.closure ({u,v} : Set E)) < 240 :=
  ⟨inferInstance,exponent,⟨_,_,_,three_generators⟩,pair_strict⟩

/-- The subgroup in the original question may be the entire group. -/
theorem negative :
    ¬ (∀ (G : Type) [Group G] [Finite G], ∃ x y : G,
      Monoid.exponent (Subgroup.closure ({x,y} : Set G)) = Monoid.exponent G) := by
  intro h
  obtain ⟨x,y,e⟩ := h E
  exact (pair_strict x y).ne (e.trans exponent)

#print axioms internal_pair_bound
#print axioms headline
#print axioms negative
end
end Kourovka2049
