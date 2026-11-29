import Mathlib.Algebra.Lie.Nilpotent

/-! Homogeneous weight identities for the Lie-algebra reduction in the mixed-order branch. -/

namespace CharacterTables.MixedLieWeights

variable {W L : Type*} [AddCommGroup W] [LieRing L]

/-- The homogeneous membership relation and the two ternary identities.
The parameter `W` can in particular be an odd cyclic weight group. -/
structure WeightRelations (W L : Type*) [AddCommGroup W] [LieRing L] where
  member : W → L → Prop
  zeroWeight : ∀ {x}, member 0 x → x = 0
  bracket : ∀ {i j x y}, member i x → member j y → member (i + j) ⁅x, y⁆
  distinct : ∀ {i j k x y z}, member i x → member j y → member k z →
    i ≠ j → i ≠ k → j ≠ k → ⁅x, ⁅y, z⁆⁆ = 0
  polarized : ∀ {i j x z y}, member i x → member i z → member j y →
    i ≠ j → ⁅x, ⁅z, y⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0

namespace WeightRelations

variable (weights : WeightRelations W L)

/-- Jacobi and polarization convert the repeated weight to a bracket in
the doubled weight. -/
theorem repeated_double {i j : W} {x z y : L} (hx : weights.member i x)
    (hz : weights.member i z) (hy : weights.member j y) (hij : i ≠ j) :
    (2 : ℕ) • ⁅x, ⁅z, y⁆⁆ = ⁅⁅x, z⁆, y⁆ := by
  have hp := weights.polarized hx hz hy hij
  have hswap : ⁅z, ⁅x, y⁆⁆ = -⁅x, ⁅z, y⁆⁆ := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_comm] using hp
  rw [lie_lie, hswap, sub_neg_eq_add, two_nsmul]

private theorem skew (x y : L) : ⁅x, y⁆ = -⁅y, x⁆ := (lie_skew x y).symm

private theorem swapped {i j : W} {x z y : L} (hx : weights.member i x)
    (hz : weights.member i z) (hy : weights.member j y) (hij : i ≠ j) :
    ⁅x, ⁅z, y⁆⁆ = -⁅z, ⁅x, y⁆⁆ :=
  eq_neg_of_add_eq_zero_left (weights.polarized hx hz hy hij)

private theorem zero_of_weight {i : W} {x : L} (hx : weights.member i x)
    (hne : x ≠ 0) : i ≠ 0 := by
  rintro rfl
  exact hne (weights.zeroWeight hx)

private theorem twoWeight_ne (i : W) (hi : i ≠ 0) : i + i ≠ i := by
  intro h
  exact hi (add_left_cancel (h.trans (add_zero i).symm))

private theorem sum_left_ne (i j : W) (hj : j ≠ 0) : i + j ≠ i := by
  intro h
  exact hj (add_left_cancel (h.trans (add_zero i).symm))

private theorem sum_right_ne (i j : W) (hi : i ≠ 0) : i + j ≠ j := by
  intro h
  exact hi (add_right_cancel (h.trans (zero_add j).symm))

private theorem distinct_pairs_shared (odd : ∀ i : W, i + i = 0 → i = 0)
    {i j k : W} {x y z t : L} (hx : weights.member i x) (hy : weights.member j y)
    (hz : weights.member i z) (ht : weights.member k t) (hij : i ≠ j) (hik : i ≠ k) :
    ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0 := by
  by_contra h
  have hx' : x ≠ 0 := by rintro rfl; exact h (by simp)
  have hy' : y ≠ 0 := by rintro rfl; exact h (by simp)
  have ht' : t ≠ 0 := by rintro rfl; exact h (by simp)
  have hi := weights.zero_of_weight hx hx'
  have hj := weights.zero_of_weight hy hy'
  have hk := weights.zero_of_weight ht ht'
  have h₁ : i + k = j := by
    by_contra h₁
    apply h
    rw [skew ⁅x, y⁆ ⁅z, t⁆,
      weights.distinct (weights.bracket hz ht) hx hy (sum_left_ne i k hk) h₁ hij, neg_zero]
  have h₂ : i + j = k := by
    by_contra h₂
    exact h (weights.distinct (weights.bracket hx hy) hz ht (sum_left_ne i j hj) h₂ hik)
  have htwice : i + i = 0 := by
    apply add_right_cancel (b := k)
    calc
      (i + i) + k = i + (i + k) := add_assoc _ _ _
      _ = k := by rw [h₁, h₂]
      _ = 0 + k := (zero_add k).symm
  exact hi (odd i htwice)

private theorem disjoint_pairs {i j k m : W} {x y z t : L}
    (hx : weights.member i x) (hy : weights.member j y)
    (hz : weights.member k z) (ht : weights.member m t) (hij : i ≠ j)
    (hik : i ≠ k) (him : i ≠ m) (hjk : j ≠ k) (hjm : j ≠ m) :
    ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0 := by
  rw [leibniz_lie, skew ⁅x, y⁆ z, skew ⁅x, y⁆ t,
    weights.distinct hz hx hy hik.symm hjk.symm hij,
    weights.distinct ht hx hy him.symm hjm.symm hij]
  simp

private theorem pure_pairs_different {i j : W} {x y z t : L}
    (hx : weights.member i x) (hy : weights.member i y)
    (hz : weights.member j z) (ht : weights.member j t) (hij : i ≠ j) :
    ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0 := by
  by_contra h
  have hx' : x ≠ 0 := by rintro rfl; exact h (by simp)
  have hz' : z ≠ 0 := by rintro rfl; exact h (by simp)
  have hi := weights.zero_of_weight hx hx'
  have hj := weights.zero_of_weight hz hz'
  have vanishes {r s : L} (hr : weights.member j r) (hs : weights.member j s) :
      ⁅r, ⁅⁅x, y⁆, s⁆⁆ = 0 := by
    rw [← weights.repeated_double hx hy hs hij, lie_nsmul,
      weights.distinct hr hx (weights.bracket hy hs) (Ne.symm hij) (sum_right_ne i j hi).symm
        (sum_left_ne i j hj).symm]
    simp
  exact h (by rw [leibniz_lie, skew ⁅⁅x, y⁆, z⁆ t, vanishes ht hz, vanishes hz ht]; simp)

private theorem shared_pure_mixed (odd : ∀ i : W, i + i = 0 → i = 0)
    {i j : W} {x y z t : L} (hx : weights.member i x) (hy : weights.member i y)
    (hz : weights.member i z) (ht : weights.member j t) (hij : i ≠ j) :
    ⁅⁅x, t⁆, ⁅y, z⁆⁆ = 0 := by
  by_contra hn
  have hx' : x ≠ 0 := by rintro rfl; exact hn (by simp)
  have hi := weights.zero_of_weight hx hx'
  have hd := twoWeight_ne i hi
  have hj : j = i + i := by
    by_contra h
    apply hn
    rw [skew ⁅x, t⁆ ⁅y, z⁆,
      weights.distinct (weights.bracket hy hz) hx ht hd (Ne.symm h) hij, neg_zero]
  subst j
  have htriple : i ≠ i + (i + i) := by
    intro h
    exact hi (odd i (add_left_cancel ((add_zero i).trans h)).symm)
  let U (x y z : L) := ⁅x, ⁅y, ⁅z, t⁆⁆⁆
  let B (x y z : L) := ⁅⁅x, t⁆, ⁅y, z⁆⁆
  have u23 {x y z : L} (hy : weights.member i y) (hz : weights.member i z) :
      U x y z = -U x z y := by
    unfold U
    rw [weights.swapped hy hz ht hd.symm, lie_neg]
  have u12 {x y z : L} (hx : weights.member i x) (hy : weights.member i y)
      (hz : weights.member i z) : U x y z = -U y x z :=
    weights.swapped hx hy (weights.bracket hz ht) htriple
  have cyc {x y z : L} (hx : weights.member i x) (hy : weights.member i y)
      (hz : weights.member i z) : U x y z = U y z x := by
    rw [u12 hx hy hz, u23 hx hz, neg_neg]
  have jacTerm {x y z : L} (hx : weights.member i x) (hy : weights.member i y)
      (hz : weights.member i z) : ⁅t, ⁅x, ⁅y, z⁆⁆⁆ = B x y z := by
    have h := weights.polarized ht (weights.bracket hy hz) hx hd
    rw [skew ⁅y, z⁆ x, skew t x, lie_neg, lie_neg,
      ← skew ⁅x, t⁆ ⁅y, z⁆] at h
    exact neg_injective (eq_neg_of_add_eq_zero_left h)
  have b_eq {x y z : L} (hx : weights.member i x) (hy : weights.member i y)
      (hz : weights.member i z) : B x y z = -((2 : ℕ) • U x y z) := by
    change ⁅⁅x, t⁆, ⁅y, z⁆⁆ =
      -((2 : ℕ) • ⁅x, ⁅y, ⁅z, t⁆⁆⁆)
    rw [skew ⁅x, t⁆ ⁅y, z⁆, lie_lie]
    change -(U y z x - U z y x) = -((2 : ℕ) • U x y z)
    rw [← cyc hx hy hz, u12 hz hy hx, ← cyc hx hy hz]
    abel
  have second : B x y z = -((2 : ℕ) • U x y z) - B x y z := by
    change ⁅⁅x, t⁆, ⁅y, z⁆⁆ =
      -((2 : ℕ) • ⁅x, ⁅y, ⁅z, t⁆⁆⁆) - B x y z
    rw [lie_lie, jacTerm hx hy hz]
    rw [skew t ⁅y, z⁆, ← weights.repeated_double hy hz ht hd.symm, lie_neg, lie_nsmul]
  rw [← b_eq hx hy hz, sub_self] at second
  exact hn second

private theorem all_same (cancelTwo : ∀ x : L, (2 : ℕ) • x = 0 → x = 0)
    {i : W} {x y z t : L} (hx : weights.member i x) (hy : weights.member i y)
    (hz : weights.member i z) (ht : weights.member i t) :
    ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0 := by
  by_contra h
  have hx' : x ≠ 0 := by rintro rfl; exact h (by simp)
  have hi := weights.zero_of_weight hx hx'
  have hd := (twoWeight_ne i hi).symm
  let T (x y z t : L) := ⁅x, ⁅y, ⁅z, t⁆⁆⁆
  have t₂ {x y z t : L} (hx : weights.member i x) (hy : weights.member i y)
      (hz : weights.member i z) (ht : weights.member i t) :
      (2 : ℕ) • T x y z t = ⁅⁅x, y⁆, ⁅z, t⁆⁆ :=
    weights.repeated_double hx hy (weights.bracket hz ht) hd
  have s12 {x y z t : L} (hx : weights.member i x) (hy : weights.member i y)
      (hz : weights.member i z) (ht : weights.member i t) :
      T x y z t = -T y x z t :=
    weights.swapped hx hy (weights.bracket hz ht) hd
  have s34 (x y z t : L) : T x y z t = -T x y t z := by
    unfold T
    rw [skew z t, lie_neg, lie_neg]
  have pairSwap {x y z t : L} (hx : weights.member i x) (hy : weights.member i y)
      (hz : weights.member i z) (ht : weights.member i t) :
      T x y z t = -T z t x y := by
    apply eq_neg_of_add_eq_zero_left
    apply cancelTwo
    rw [nsmul_add, t₂ hz ht hx hy, t₂ hx hy hz ht, skew ⁅z, t⁆ ⁅x, y⁆, add_neg_cancel]
  have jac (x y z t : L) : T x y z t + T x z t y + T x t y z = 0 := by
    unfold T
    rw [← lie_add, ← lie_add, lie_jacobi, lie_zero]
  have eq1 := jac x y z t
  have eq2 := jac y x z t
  have term1 : T y x z t = -T x y z t := s12 hy hx hz ht
  have term2 : T y z t x = T x t y z := by
    rw [pairSwap hy hz ht hx, s12 ht hx hy hz, neg_neg]
  have term3 : T y t x z = T x z t y := by
    rw [pairSwap hy ht hx hz, s34 x z y t, neg_neg]
  rw [term1, term2, term3] at eq2
  have hdouble : (2 : ℕ) • T x y z t = 0 := by
    calc
      _ = (T x y z t + T x z t y + T x t y z) -
          (-T x y z t + T x t y z + T x z t y) := by abel
      _ = 0 := by rw [eq1, eq2, sub_zero]
  exact h ((t₂ hx hy hz ht).symm.trans hdouble)

/-- Any pair of homogeneous commutators has zero bracket. The arithmetic
hypotheses hold for odd cyclic weights and additive groups of characteristic prime
to two. -/
theorem pair_bracket_zero (odd : ∀ i : W, i + i = 0 → i = 0)
    (cancelTwo : ∀ x : L, (2 : ℕ) • x = 0 → x = 0)
    {i j k m : W} {x y z t : L} (hx : weights.member i x) (hy : weights.member j y)
    (hz : weights.member k z) (ht : weights.member m t) :
    ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0 := by
  have mixed_pure {i j k : W} {x y z t : L} (hx : weights.member i x)
      (hy : weights.member j y) (hz : weights.member k z) (ht : weights.member k t)
      (hij : i ≠ j) : ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0 := by
    by_cases hik : i = k
    · subst k
      exact weights.shared_pure_mixed odd hx hz ht hy hij
    by_cases hjk : j = k
    · subst k
      rw [skew x y, neg_lie,
        weights.shared_pure_mixed odd hy hz ht hx (Ne.symm hij), neg_zero]
    exact weights.disjoint_pairs hx hy hz ht hij hik hik hjk hjk
  by_cases hij : i = j
  · subst j
    by_cases hkm : k = m
    · subst m
      by_cases hik : i = k
      · subst k
        exact weights.all_same cancelTwo hx hy hz ht
      · exact weights.pure_pairs_different hx hy hz ht hik
    · rw [skew ⁅x, y⁆ ⁅z, t⁆, mixed_pure hz ht hx hy hkm, neg_zero]
  by_cases hkm : k = m
  · subst m
    exact mixed_pure hx hy hz ht hij
  by_cases hik : i = k
  · subst k
    exact weights.distinct_pairs_shared odd hx hy hz ht hij hkm
  by_cases him : i = m
  · subst m
    rw [skew z t, lie_neg, weights.distinct_pairs_shared odd hx hy ht hz hij (Ne.symm hkm),
      neg_zero]
  by_cases hjk : j = k
  · subst k
    rw [skew x y, neg_lie, weights.distinct_pairs_shared odd hy hx hz ht (Ne.symm hij) hkm,
      neg_zero]
  by_cases hjm : j = m
  · subst m
    rw [skew x y, skew z t, neg_lie, lie_neg,
      weights.distinct_pairs_shared odd hy hx ht hz (Ne.symm hij) (Ne.symm hkm), neg_zero, neg_zero]
  exact weights.disjoint_pairs hx hy hz ht hij hik him hjk hjm

/-- The homogeneous right-normed fourfold bracket vanishes. The only
requirements on the additive weight group and Lie ring are the displayed
cancellation conditions. -/
theorem fourfold_bracket_zero (odd : ∀ i : W, i + i = 0 → i = 0)
    (cancelTwo : ∀ x : L, (2 : ℕ) • x = 0 → x = 0)
    {i j r s : W} {x y u v : L} (hx : weights.member i x) (hy : weights.member j y)
    (hu : weights.member r u) (hv : weights.member s v) :
    ⁅u, ⁅v, ⁅x, y⁆⁆⁆ = 0 := by
  have commute : ⁅u, ⁅v, ⁅x, y⁆⁆⁆ = ⁅v, ⁅u, ⁅x, y⁆⁆⁆ := by
    have h := weights.pair_bracket_zero odd cancelTwo hu hv hx hy
    rw [lie_lie] at h
    exact sub_eq_zero.mp h
  have sumWeight := weights.bracket hx hy
  have outer_eq_sum {u v : L} {s : W} (hu : weights.member (i + j) u)
      (hv : weights.member s v) (hs : i + j ≠ s) : ⁅u, ⁅v, ⁅x, y⁆⁆⁆ = 0 := by
    rw [skew v ⁅x, y⁆, lie_neg, weights.swapped hu sumWeight hv hs, neg_neg,
      skew ⁅x, y⁆ ⁅u, v⁆, weights.pair_bracket_zero odd cancelTwo hu hv hx hy,
      neg_zero]
  by_cases hr : r = i + j
  · subst r
    by_cases hs : s = i + j
    · subst s
      by_contra hn
      have hx' : x ≠ 0 := by rintro rfl; exact hn (by simp)
      have hy' : y ≠ 0 := by rintro rfl; exact hn (by simp)
      have hi := weights.zero_of_weight hx hx'
      have hj := weights.zero_of_weight hy hy'
      by_cases hij : i = j
      · subst j
        have hd := twoWeight_ne i hi
        have htriple : i ≠ i + (i + i) := by
          intro h
          exact hi (odd i (add_left_cancel ((add_zero i).trans h)).symm)
        have hsum : i + i ≠ i + (i + i) := by
          rw [add_comm i (i + i)]
          exact (sum_left_ne (i + i) i hi).symm
        apply hn
        rw [skew v ⁅x, y⁆, ← weights.repeated_double hx hy hv hd.symm,
          lie_neg, lie_nsmul, weights.distinct hu hx (weights.bracket hy hv) hd hsum htriple]
        simp
      · exact hn (by rw [weights.distinct hv hx hy (sum_left_ne i j hj)
          (sum_right_ne i j hi) hij, lie_zero])
    · exact outer_eq_sum hu hv (Ne.symm hs)
  by_cases hs : s = i + j
  · subst s
    rw [commute]
    exact outer_eq_sum hv hu (Ne.symm hr)
  by_cases heq : r = s
  · subst s
    apply cancelTwo
    rw [two_nsmul]
    calc
      _ = ⁅u, ⁅v, ⁅x, y⁆⁆⁆ + ⁅v, ⁅u, ⁅x, y⁆⁆⁆ :=
        congrArg (fun w => ⁅u, ⁅v, ⁅x, y⁆⁆⁆ + w) commute
      _ = 0 := weights.polarized hu hv sumWeight hr
  exact weights.distinct hu hv sumWeight heq hr hs

private def lieLeft (x : L) : L →+ L where
  toFun y := ⁅x, y⁆
  map_zero' := lie_zero x
  map_add' := lie_add x

private def lieRight (y : L) : L →+ L where
  toFun x := ⁅x, y⁆
  map_zero' := zero_lie y
  map_add' x z := add_lie x z y

private theorem extends_zero (f : L →+ L)
    (span : AddSubgroup.closure {x : L | ∃ i, weights.member i x} = ⊤)
    (hzero : ∀ i x, weights.member i x → f x = 0) (x : L) : f x = 0 := by
  have hle : AddSubgroup.closure {x : L | ∃ i, weights.member i x} ≤ f.ker := by
    apply (AddSubgroup.closure_le f.ker).mpr
    rintro x ⟨i, hx⟩
    exact AddMonoidHom.mem_ker.mpr (hzero i x hx)
  rw [span] at hle
  exact AddMonoidHom.mem_ker.mp (hle (AddSubgroup.mem_top x))

/-- When the homogeneous spaces generate the additive group, all
right-normed brackets of length four vanish. -/
theorem fourfold_bracket_zero_of_span
    (span : AddSubgroup.closure {x : L | ∃ i, weights.member i x} = ⊤)
    (odd : ∀ i : W, i + i = 0 → i = 0)
    (cancelTwo : ∀ x : L, (2 : ℕ) • x = 0 → x = 0)
    (x y u v : L) : ⁅u, ⁅v, ⁅x, y⁆⁆⁆ = 0 := by
  refine weights.extends_zero (lieRight ⁅v, ⁅x, y⁆⁆) span (fun r u hu => ?_) u
  refine weights.extends_zero ((lieLeft u).comp (lieRight ⁅x, y⁆)) span (fun s v hv => ?_) v
  refine weights.extends_zero ((lieLeft u).comp ((lieLeft v).comp (lieRight y))) span
    (fun i x hx => ?_) x
  refine weights.extends_zero ((lieLeft u).comp ((lieLeft v).comp (lieLeft x))) span
    (fun j y hy => ?_) y
  exact weights.fourfold_bracket_zero odd cancelTwo hx hy hu hv


/-- When the homogeneous elements generate, the bracket of any two
commutators vanishes. -/
theorem pair_bracket_zero_of_span
    (span : AddSubgroup.closure {x : L | ∃ i, weights.member i x} = ⊤)
    (odd : ∀ i : W, i + i = 0 → i = 0)
    (cancelTwo : ∀ x : L, (2 : ℕ) • x = 0 → x = 0)
    (x y z t : L) : ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0 := by
  rw [lie_lie, weights.fourfold_bracket_zero_of_span span odd cancelTwo z t x y,
    weights.fourfold_bracket_zero_of_span span odd cancelTwo z t y x, sub_zero]

private theorem extendsLower (n : ℕ) (f : L →+ L)
    (h : ∀ x y : L, y ∈ LieModule.lowerCentralSeries ℤ L L n → f ⁅x, y⁆ = 0)
    (z : L) (hz : z ∈ LieModule.lowerCentralSeries ℤ L L (n + 1)) : f z = 0 := by
  have hle : (LieModule.lowerCentralSeries ℤ L L (n + 1)).toSubmodule ≤
      LinearMap.ker f.toIntLinearMap := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, y, hy, rfl⟩
    exact LinearMap.mem_ker.mpr (h x y hy)
  have inKer : z ∈ LinearMap.ker f.toIntLinearMap := hle hz
  exact (LinearMap.mem_ker.mp inKer : f.toIntLinearMap z = 0)

/-- Mathlib indexes the whole Lie ring by zero, so term three is the fourth
lower central term in the usual indexing. -/
theorem fourth_lower_central_eq_bot
    (span : AddSubgroup.closure {x : L | ∃ i, weights.member i x} = ⊤)
    (odd : ∀ i : W, i + i = 0 → i = 0)
    (cancelTwo : ∀ x : L, (2 : ℕ) • x = 0 → x = 0) :
    LieModule.lowerCentralSeries ℤ L L 3 = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  apply (LieSubmodule.mem_bot z).mpr
  refine extendsLower 2 (AddMonoidHom.id L) (fun u z hz => ?_) z hz
  refine extendsLower 1 (lieLeft u) (fun v y hy => ?_) z hz
  refine extendsLower 0 ((lieLeft u).comp (lieLeft v)) (fun x y _ => ?_) y hy
  exact weights.fourfold_bracket_zero_of_span span odd cancelTwo x y u v

#print axioms pair_bracket_zero_of_span
#print axioms fourth_lower_central_eq_bot

end WeightRelations

end CharacterTables.MixedLieWeights
