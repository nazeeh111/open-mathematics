import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation

namespace ExponentObstruction

variable {E Q : Type*} [Group E] [Group Q]

/-- Every group with exponent 240 realizes the three maximal prime powers.
The elements need not be the same. -/
theorem orders_of_exponent_240 (C : Type*) [Group C] (h : Monoid.exponent C = 240) :
    (∃ x : C, orderOf x = 16) ∧ (∃ y : C, orderOf y = 3) ∧ (∃ z : C, orderOf z = 5) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have misses (n : ℕ) (hn : ¬240 ∣ n) : ∃ x : C, x^n ≠ 1 := by
    by_contra! hall
    exact hn (h ▸ Monoid.exponent_dvd_of_forall_pow_eq_one hall)
  have kills (x : C) : x^240 = 1 := h ▸ Monoid.pow_exponent_eq_one x
  obtain ⟨x,hx⟩ := misses 120 (by decide)
  obtain ⟨y,hy⟩ := misses 80 (by decide)
  obtain ⟨z,hz⟩ := misses 48 (by decide)
  refine ⟨⟨x^15, ?_⟩, ⟨y^80, ?_⟩, ⟨z^48, ?_⟩⟩
  · change orderOf (x^15) = 2^(3+1)
    apply orderOf_eq_prime_pow
    · rw [← pow_mul]; exact hx
    · rw [← pow_mul]; exact kills x
  · apply orderOf_eq_prime
    · rw [← pow_mul]; exact kills y
    · exact hy
  · apply orderOf_eq_prime
    · rw [← pow_mul]; exact kills z
    · exact hz

/-- A prime-order element retains its order if that prime does not divide
a power killing the kernel. -/
theorem prime_order_in_image (f : E →* Q) (m : ℕ) (kernel : ∀ x ∈ f.ker, x^m = 1)
    (x : E) {p : ℕ} (hp : p.Prime) (hx : orderOf x = p) (cop : ¬p ∣ m) :
    orderOf (f x) = p := by
  have div := orderOf_map_dvd f x
  rw [hx] at div
  rcases (Nat.dvd_prime hp).mp div with one | prime
  · have hk : x ∈ f.ker := orderOf_eq_one_iff.mp one
    exact False.elim (cop (hx ▸ orderOf_dvd_of_pow_eq_one (kernel x hk)))
  · exact prime

/-- An eight-power law away from the good images forces a full-exponent
subgroup onto Q, provided a good image together with elements of orders
three and five suffices for a subgroup of Q to be all of Q. -/
theorem full_image (f : E →* Q) (good : Set Q) (kernel : ∀ x ∈ f.ker, x^8 = 1)
    (bad : ∀ x : E, x^16 = 1 → f x ∉ good → x^8 = 1)
    (generate : ∀ D : Subgroup Q, (∃ x ∈ D, x ∈ good) →
      (∃ x ∈ D, orderOf x = 3) → (∃ x ∈ D, orderOf x = 5) → D = ⊤)
    (H : Subgroup E) (full : Monoid.exponent H = 240) : H.map f = ⊤ := by
  obtain ⟨⟨a,ha⟩, ⟨b,hb⟩, ⟨c,hc⟩⟩ := orders_of_exponent_240 H full
  have oa : orderOf (a : E) = 16 := by simpa using ha
  have ob : orderOf (b : E) = 3 := by simpa using hb
  have oc : orderOf (c : E) = 5 := by simpa using hc
  apply generate
  · refine ⟨f a, ⟨a,a.property,rfl⟩, ?_⟩
    by_contra wrong
    have e16 : (a : E)^16 = 1 := oa ▸ pow_orderOf_eq_one (a : E)
    have d := orderOf_dvd_of_pow_eq_one (bad a e16 wrong)
    rw [oa] at d
    exact (by decide : ¬16 ∣ 8) d
  · exact ⟨f b, ⟨b,b.property,rfl⟩, prime_order_in_image f 8 kernel b (by decide) ob (by decide)⟩
  · exact ⟨f c, ⟨c,c.property,rfl⟩, prime_order_in_image f 8 kernel c (by decide) oc (by decide)⟩

/-- An ambient pair cannot realize the full exponent when every subgroup
of that exponent covers the quotient and no pair generates the quotient. -/
theorem no_witness_pair (f : E →* Q) (covers : ∀ H : Subgroup E,
    Monoid.exponent H = Monoid.exponent E → H.map f = ⊤)
    (needThree : ∀ u v : Q, Subgroup.closure ({u,v} : Set Q) ≠ ⊤) (x y : E) :
    Monoid.exponent (Subgroup.closure ({x,y} : Set E)) ≠ Monoid.exponent E := by
  intro full
  have surj := covers _ full
  rw [MonoidHom.map_closure, Set.image_pair] at surj
  exact needThree (f x) (f y) surj

theorem alternating_five_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have count := two_mul_card_alternatingGroup (α := Fin 5)
  rw [Fintype.card_perm, Fintype.card_fin] at count
  rw [Nat.card_eq_fintype_card]
  change 2 * Fintype.card (alternatingGroup (Fin 5)) = 120 at count
  omega

/-- Every even permutation of five letters has order dividing 30. -/
theorem alternating_five_pow (a : alternatingGroup (Fin 5)) : a^30 = 1 := by
  classical
  apply Subtype.ext
  change (a.val)^30 = 1
  rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
  intro n hn
  have lo := Equiv.Perm.two_le_of_mem_cycleType hn
  have hi : n ≤ 5 := by
    have bounds := a.val.support.card_le_univ
    rw [← Equiv.Perm.sum_cycleType, Fintype.card_fin] at bounds
    obtain ⟨m,hm⟩ := Multiset.exists_cons_of_mem hn
    rw [hm, Multiset.sum_cons] at bounds
    omega
  interval_cases n
  · decide
  · decide
  · exfalso
    have sign := Equiv.Perm.mem_alternatingGroup.mp a.property
    rw [Equiv.Perm.sign_of_cycleType,
      Equiv.Perm.cycleType_of_card_le_mem_cycleType_add_two (by decide) hn] at sign
    simp [show Odd 5 by decide] at sign
  · decide

/-- A subgroup of A₅ containing a 3-element and a 5-element is all of A₅.
A proper subgroup would have index at most four. Simplicity makes the
coset action faithful, which is impossible by its order. -/
theorem alternating_five_generation (D : Subgroup (alternatingGroup (Fin 5)))
    (three : ∃ x ∈ D, orderOf x = 3) (five : ∃ x ∈ D, orderOf x = 5) : D = ⊤ := by
  classical
  obtain ⟨x,hx,h3⟩ := three
  obtain ⟨y,hy,h5⟩ := five
  have orders (a : D) := orderOf_dvd_natCard a
  have d3 : 3 ∣ Nat.card D := by simpa [h3] using orders ⟨x,hx⟩
  have d5 : 5 ∣ Nat.card D := by simpa [h5] using orders ⟨y,hy⟩
  have d15 : 15 ∣ Nat.card D := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd d3 d5
  have h60 := alternating_five_card
  have ht := D.index_mul_card
  rw [h60] at ht
  have ge := Nat.le_of_dvd (Nat.card_pos : 0 < Nat.card D) d15
  have hi : D.index ≤ 4 := by
    have := Nat.mul_le_mul_left D.index ge
    omega
  by_contra hproper
  have core_bot : D.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D.normalCore D.normalCore_normal with h | h
    · exact h
    · exact False.elim (hproper (top_le_iff.mp (h ▸ D.normalCore_le)))
  have inject_order : D.normalCore.index ∣ D.index.factorial := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, D.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom _ _).range
  rw [core_bot, Subgroup.index_bot, h60] at inject_order
  have bound := Nat.le_of_dvd (Nat.factorial_pos _) inject_order
  have small := Nat.factorial_le hi
  change D.index.factorial ≤ 24 at small
  omega

/-- Lifting the A₅ generation step through an abelian kernel. A good
translation whose conjugates generate the kernel forces the full image. -/
theorem affine_generation (lin : Q →* alternatingGroup (Fin 5))
    (two : ∀ x ∈ lin.ker, x^2 = 1) (D : Subgroup Q) (u : Q)
    (member : u ∈ D) (translation : u ∈ lin.ker)
    (orbit : lin.ker ≤ Subgroup.normalClosure ({u} : Set Q))
    (three : ∃ x ∈ D, orderOf x = 3) (five : ∃ x ∈ D, orderOf x = 5) : D = ⊤ := by
  obtain ⟨x,hx,h3⟩ := three
  obtain ⟨y,hy,h5⟩ := five
  have onto : D.map lin = ⊤ := alternating_five_generation _
    ⟨lin x, ⟨x,hx,rfl⟩, prime_order_in_image lin 2 two x (by decide) h3 (by decide)⟩
    ⟨lin y, ⟨y,hy,rfl⟩, prime_order_in_image lin 2 two y (by decide) h5 (by decide)⟩
  have lift (q : Q) : ∃ d ∈ D, lin d = lin q := by
    have : lin q ∈ D.map lin := onto ▸ Subgroup.mem_top _
    exact this
  have decomp (q : Q) : ∃ d ∈ D, ∃ k ∈ lin.ker, q = d*k := by
    obtain ⟨d,hd,eq⟩ := lift q
    refine ⟨d,hd,d⁻¹*q,?_,by simp⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, eq, inv_mul_cancel]
  have commute (k : Q) (hk : k ∈ lin.ker) : Commute k u := by
    have kills (a : lin.ker) : orderOf a ∣ 2 := by
      apply orderOf_dvd_of_pow_eq_one
      apply Subtype.ext
      exact two a a.property
    have result := Commute.of_orderOf_dvd_two kills (⟨k,hk⟩ : lin.ker) ⟨u,translation⟩
    exact congrArg Subtype.val result.eq
  have kernel_le : lin.ker ≤ D := by
    apply orbit.trans
    apply (Subgroup.closure_le D).mpr
    intro v hv
    obtain ⟨u',hu',huv⟩ := Group.mem_conjugatesOfSet_iff.mp hv
    have : u' = u := hu'
    subst u'
    obtain ⟨q,rfl⟩ := isConj_iff.mp huv
    obtain ⟨d,hd,k,hk,rfl⟩ := decomp q
    simpa only [mul_inv_rev, mul_assoc, (commute k hk).left_comm, mul_inv_cancel_left] using
      (show d * (u * d⁻¹) ∈ D from D.mul_mem hd (D.mul_mem member (D.inv_mem hd)))
  apply top_le_iff.mp
  intro q _
  obtain ⟨d,hd,k,hk,rfl⟩ := decomp q
  exact D.mul_mem hd (kernel_le hk)

private abbrev Mat (k : Type*) := Matrix (Fin 2) (Fin 2) k

private def mat {k : Type*} (a b c d : k) : Mat k := !![a,b;c,d]

/-- Every additive subgroup containing all determinant-one left translates
of an invertible two-by-two matrix is the entire matrix space. The four
matrix units with arbitrary coefficients are differences of determinant-one
matrices, so this holds over any field, including the four-element field. -/
theorem invertible_matrix_orbit_span {k : Type*} [Field k] (M : Mat k) (invertible : IsUnit M)
    (U : AddSubgroup (Mat k)) (orbit : ∀ A : Mat k, A.det = 1 → A*M ∈ U) : U = ⊤ := by
  classical
  let V := U.comap (AddMonoidHom.mulRight M)
  have mem (a b c d : k) (h : a*d-b*c=1) : mat a b c d ∈ V := by
    exact orbit _ (by simpa [mat, Matrix.det_fin_two] using h)
  have idm := mem 1 0 0 1 (by simp)
  have off := mem 0 1 (-1) 0 (by simp)
  have all (A : Mat k) : A ∈ V := by
    have h₁ := V.sub_mem (mem (A 0 0) 1 (-1) 0 (by simp)) off
    have h₂ := V.sub_mem (mem 1 (A 0 1) 0 1 (by simp)) idm
    have h₃ := V.sub_mem (mem 1 0 (A 1 0) 1 (by simp)) idm
    have h₄ := V.sub_mem (mem 0 1 (-1) (A 1 1) (by simp)) off
    convert V.add_mem (V.add_mem h₁ h₂) (V.add_mem h₃ h₄) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
  obtain ⟨u,hu⟩ := invertible
  apply top_le_iff.mp
  intro A _
  have hA : (A*(↑u⁻¹ : Mat k))*M ∈ U := all (A*(↑u⁻¹ : Mat k))
  simpa [← hu, mul_assoc] using hA

/-- Final combination, with the hypotheses on the concrete extension
and quotient explicit. Its conclusion uses ordinary subgroup closure. -/
theorem no_pair_of_affine_obstruction (f : E →* Q) (lin : Q →* alternatingGroup (Fin 5))
    (good : Set Q) (e240 : Monoid.exponent E = 240) (kernel : ∀ x ∈ f.ker, x^8 = 1)
    (two : ∀ x ∈ lin.ker, x^2 = 1)
    (bad : ∀ x : E, x^16 = 1 → f x ∉ good → x^8 = 1)
    (translation : ∀ u ∈ good, u ∈ lin.ker)
    (orbit : ∀ u ∈ good, lin.ker ≤ Subgroup.normalClosure ({u} : Set Q))
    (needThree : ∀ u v : Q, Subgroup.closure ({u,v} : Set Q) ≠ ⊤) (x y : E) :
    Monoid.exponent (Subgroup.closure ({x,y} : Set E)) ≠ Monoid.exponent E := by
  apply no_witness_pair f _ needThree
  intro H hH
  apply full_image f good kernel bad _ H (hH.trans e240)
  rintro D ⟨u,hu,hgood⟩
  exact affine_generation lin two D u hu (translation u hgood) (orbit u hgood)

/-- Derive the exponent 240 from the kernel and power tests. The maximum
2-power is supplied by a single surviving eighth power over the good locus;
odd prime divisibility comes from the actual alternating quotient. -/
theorem exponent_from_power_laws (f : E →* Q) (lin : Q →* alternatingGroup (Fin 5))
    (onto : Function.Surjective (lin.comp f)) (good : Set Q)
    (kernel : ∀ x ∈ f.ker, x^8 = 1) (two : ∀ x ∈ lin.ker, x^2 = 1)
    (bad : ∀ x : E, (f x)^4 = 1 → f x ∉ good → x^8 = 1)
    (translation : ∀ u ∈ good, u ∈ lin.ker) (witness : ∃ t : E, f t ∈ good ∧ t^8 ≠ 1) :
    Monoid.exponent E = 240 := by
  have boundGood (x : E) (hx : f x ∈ good) : x^16 = 1 := by
    have hk : x^2 ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_pow]
      exact two _ (translation _ hx)
    simpa only [← pow_mul] using kernel _ hk
  have boundQ (q : Q) : q^60 = 1 := by
    have hk : q^30 ∈ lin.ker := by rw [MonoidHom.mem_ker, map_pow, alternating_five_pow]
    simpa only [← pow_mul] using two _ hk
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    change x^(15*16) = 1
    rw [pow_mul]
    by_cases h : f (x^15) ∈ good
    · exact boundGood _ h
    · have q4 : (f (x^15))^4 = 1 := by simpa only [map_pow, ← pow_mul] using boundQ (f x)
      have h8 := bad _ q4 h
      rw [show (16 : ℕ) = 8*2 by decide, pow_mul, h8, one_pow]
  · obtain ⟨t,ht,ht8⟩ := witness
    have o16 : orderOf t = 2^(3+1) := orderOf_eq_prime_pow ht8 (boundGood t ht)
    have d16 := Monoid.order_dvd_exponent t
    rw [o16] at d16
    have dOdd (p : ℕ) (prime : p.Prime) (div : p ∣ 60) : p ∣ Monoid.exponent E := by
      letI : Fact p.Prime := ⟨prime⟩
      obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := alternatingGroup (Fin 5)) p
        (alternating_five_card.symm ▸ div)
      exact dvd_trans (hz ▸ Monoid.order_dvd_exponent z) (MonoidHom.exponent_dvd onto)
    change Nat.lcm 16 (Nat.lcm 3 5) ∣ Monoid.exponent E
    exact Nat.lcm_dvd d16 (Nat.lcm_dvd (dOdd 3 (by decide) (by decide)) (dOdd 5 (by decide) (by decide)))

theorem no_pair_from_power_laws (f : E →* Q) (lin : Q →* alternatingGroup (Fin 5))
    (onto : Function.Surjective (lin.comp f)) (good : Set Q)
    (kernel : ∀ x ∈ f.ker, x^8 = 1) (two : ∀ x ∈ lin.ker, x^2 = 1)
    (bad : ∀ x : E, (f x)^4 = 1 → f x ∉ good → x^8 = 1)
    (translation : ∀ u ∈ good, u ∈ lin.ker) (witness : ∃ t : E, f t ∈ good ∧ t^8 ≠ 1)
    (orbit : ∀ u ∈ good, lin.ker ≤ Subgroup.normalClosure ({u} : Set Q))
    (needThree : ∀ u v : Q, Subgroup.closure ({u,v} : Set Q) ≠ ⊤) (x y : E) :
    Monoid.exponent (Subgroup.closure ({x,y} : Set E)) ≠ Monoid.exponent E := by
  have expE := exponent_from_power_laws f lin onto good kernel two bad translation witness
  apply no_pair_of_affine_obstruction f lin good expE kernel two _ translation orbit needThree
  intro g hg
  apply bad
  have image_dvd := orderOf_dvd_of_pow_eq_one (show (f g)^16 = 1 by rw [← map_pow,hg,map_one])
  have kills60 : (f g)^60 = 1 := by
    have hk : (f g)^30 ∈ lin.ker := by rw [MonoidHom.mem_ker, map_pow, alternating_five_pow]
    simpa only [← pow_mul] using two _ hk
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact Nat.dvd_gcd image_dvd (orderOf_dvd_of_pow_eq_one kills60)

#print axioms alternating_five_pow
#print axioms exponent_from_power_laws
#print axioms no_pair_from_power_laws
#print axioms invertible_matrix_orbit_span
#print axioms no_pair_of_affine_obstruction
#print axioms alternating_five_generation
#print axioms affine_generation
#print axioms orders_of_exponent_240
#print axioms prime_order_in_image
#print axioms full_image
#print axioms no_witness_pair
end ExponentObstruction
