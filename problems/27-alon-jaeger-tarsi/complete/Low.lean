import Blocks
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Elementary lower bounds in dimensions three and four

On the 4 by 4 by 4 input grid, a dense row removes at most thirteen
points. If a column contains a zero, set that variable last. In
four dimensions we combine this argument with a saving for a row
with two zeros and count ordered pairs of failures in the dense case.
-/

namespace AJT.Blocks
open Matrix Finset Function
attribute [local instance] AJT.WangYang.primeFive

variable {I : Type} [Fintype I] [DecidableEq I]
private abbrev Five := ZMod 5

private def cube (a : I → Five) : Finset (I → Five) :=
  Fintype.piFinset (fun i => univ.erase (a i))

private lemma mem_cube (a x : I → Five) : x ∈ cube a ↔ ∀ i, x i ≠ a i := by
  simp [cube, Fintype.mem_piFinset]

private lemma cube_size (a : I → Five) (n : Fintype.card I = 3) :
    (cube a).card = 64 := by
  simp [cube, Fintype.card_piFinset, card_erase_of_mem, ZMod.card, n]

private lemma update_sum (a : I → Five) (k : I) (P : (I → Five) → Prop)
    [DecidablePred P] :
    ∑ x ∈ cube a, ((univ.erase (a k)).filter fun y => P (update x k y)).card =
      4 * ((cube a).filter P).card := by
  let s := cube a ×ˢ (univ.erase (a k))
  let swap : (I → Five) × Five → (I → Five) × Five := fun p =>
    (update p.1 k p.2, p.1 k)
  have keep (p) (hp : p ∈ s) : swap p ∈ s := by
    obtain ⟨h,g⟩ := mem_product.mp hp
    have hh := (mem_cube _ _).mp h
    refine mem_product.mpr ⟨(mem_cube _ _).mpr ?_, mem_erase.mpr ⟨hh k, mem_univ _⟩⟩
    intro j
    change update p.1 k p.2 j ≠ a j
    by_cases hj : j = k
    · subst j
      rw [update_self]
      exact (mem_erase.mp g).1
    · rw [update_of_ne hj]
      exact hh j
  have back (p) : swap (swap p) = p := by simp [swap]
  have h : ∑ p ∈ s, (if P (swap p).1 then 1 else 0 : ℕ) =
           ∑ p ∈ s, (if P p.1 then 1 else 0 : ℕ) :=
    sum_bij' (fun p _ => swap p) (fun p _ => swap p) keep keep
      (fun p _ => back p) (fun p _ => back p) (fun p _ => rfl)
  unfold s at h
  rw [sum_product, sum_product] at h
  simp only [card_filter, mul_sum]
  refine h.trans ?_
  apply sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hx, card_erase_of_mem, ZMod.card]

private lemma row_update (A : Matrix I I Five) (x : I → Five) (i k : I) (y z : Five) :
    A.mulVec (update x k y) i = A.mulVec (update x k z) i ↔
    A i k * y = A i k * z := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase univ
       (fun j => A i j * update x k z j) (mem_univ k), update_self, update_self]
  have h : ∑ j ∈ univ.erase k, A i j * update x k y j =
           ∑ j ∈ univ.erase k, A i j * update x k z j := by
    apply sum_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1, update_of_ne (mem_erase.mp hj).1]
  rw [h, add_left_inj]

private lemma one_value (A : Matrix I I Five) (x b : I → Five) (i k : I) (h : A i k ≠ 0)
    (s : Finset Five) :
    (s.filter fun y => A.mulVec (update x k y) i = b i).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  apply mul_left_cancel₀ h
  exact (row_update A x i k u v).mp
    ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

private lemma nonzero_row (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 3) (i : I) (hn : A i ≠ 0) :
    ((cube a).filter fun x => A.mulVec x i = b i).card ≤ 16 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  have h := update_sum a k (fun x => A.mulVec x i = b i)
  have e := sum_le_sum (s := cube a) fun x _ => one_value A x b i k hk (univ.erase (a k))
  rw [h, sum_const, cube_size a n] at e
  norm_num at e
  omega


private lemma restrictions {J : Type} [DecidableEq J]
    (s : Finset I) (t : Finset J) (P : I → J → Prop)
    [∀ i, DecidablePred (P i)] (l : ℕ)
    (hit : ∀ i ∈ s, (t.filter (P i)).card ≤ l) :
    t.card ≤ (t.filter fun x => ∀ i ∈ s, ¬ P i x).card + s.card*l := by
  let B := s.biUnion (fun i => t.filter (P i))
  let G := t.filter fun x => ∀ i ∈ s, ¬ P i x
  have sub : t ⊆ G ∪ B := by
    intro x hx
    by_cases h : ∀ i ∈ s, ¬ P i x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · push Not at h
      obtain ⟨i,hi,p⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,p⟩⟩)
  refine (card_le_card sub).trans ((card_union_le G B).trans ?_)
  apply Nat.add_le_add_left
  exact card_biUnion_le.trans ((sum_le_sum hit).trans (by simp))

set_option maxHeartbeats 2400000 in
private theorem thirteen : ∀ c : Five, Fintype.card
    {x : Fin 3 → Five // (∀ i, x i ≠ 0) ∧ ∑ i, x i = c} ≤ 13 := by
  decide +kernel

private lemma dense (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 3) (i : I) (hn : ∀ j, A i j ≠ 0) :
    ((cube a).filter fun x => A.mulVec x i = b i).card ≤ 13 := by
  let e := (Fintype.equivFinOfCardEq n).symm
  let c := b i - A.mulVec a i
  let f (x : I → Five) (j : Fin 3) := A i (e j) * (x (e j) - a (e j))
  have h {x} (hx : x ∈ cube a) (hy : A.mulVec x i = b i) :
      (∀ j, f x j ≠ 0) ∧ ∑ j, f x j = c := by
    refine ⟨fun j => mul_ne_zero (hn _) (sub_ne_zero.mpr ((mem_cube _ _).mp hx _)), ?_⟩
    calc
      _ = ∑ j, A i j * (x j - a j) := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = c := by simp only [mul_sub, sum_sub_distrib, c, ← hy, Matrix.mulVec, dotProduct]
  let B := (cube a).filter fun x => A.mulVec x i = b i
  let lift (x : B) : {y : Fin 3 → Five // (∀ j, y j ≠ 0) ∧ ∑ j, y j = c} :=
    ⟨f x.val, h (mem_filter.mp x.property).1 (mem_filter.mp x.property).2⟩
  have inj : Function.Injective lift := by
    intro x y eq
    apply Subtype.ext
    funext j
    obtain ⟨k,rfl⟩ := e.surjective j
    have hz := congrFun (congrArg Subtype.val eq) k
    exact sub_left_inj.mp (mul_left_cancel₀ (hn (e k)) hz)
  have lb := (Fintype.card_le_of_injective lift inj).trans (thirteen c)
  simpa only [Fintype.card_coe] using lb

private lemma witness_card (A : Matrix I I Five) (a b : I → Five) :
    Nat.card {x // passes A a b x} =
      ((cube a).filter fun x => ∀ i, A.mulVec x i ≠ b i).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg Finset.card
  ext x
  constructor
  · intro h
    have hx : passes A a b x := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨(mem_cube a x).mpr hx.1, hx.2⟩
  · intro h
    have hx := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _, (mem_cube a x).mp hx.1, hx.2⟩

/-- If a column has a zero, at least one output test can be imposed
before that coordinate is set. Also at least one row depends on it. -/
private theorem sparse_column (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 3) (hA : IsUnit A) (k i : I) (hi : A i k = 0) :
    24 ≤ Nat.card {x // passes A a b x} := by
  let S := univ.filter (fun j => A j k = 0)
  let T := univ.filter (fun j => A j k ≠ 0)
  have sizes : S.card + T.card = 3 := by
    rw [← n, ← card_univ]
    exact card_filter_add_card_filter_not (fun j => A j k = 0)
  have spos : 0 < S.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have tpos : 0 < T.card := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ((Matrix.linearIndependent_cols_of_isUnit hA).ne_zero k)
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let good (x : I → Five) := ∀ j, A.mulVec x j ≠ b j
  let U := (cube a).filter fun x => ∀ j ∈ S, A.mulVec x j ≠ b j
  have hu : 64 ≤ U.card + S.card*16 := by
    rw [← cube_size a n]
    exact restrictions S (cube a) (fun j x => A.mulVec x j = b j) 16
      fun j _ => nonzero_row A a b n j ((Matrix.linearIndependent_rows_of_isUnit hA).ne_zero j)
  have extend (x) (hx : x ∈ U) :
      4 - T.card ≤ ((univ.erase (a k)).filter (fun y => good (update x k y))).card := by
    have low := restrictions T (univ.erase (a k)) (fun j y => A.mulVec (update x k y) j = b j)
      1 (fun j hj => one_value A x b j k (mem_filter.mp hj).2 _)
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, mul_one] at low
    refine (Nat.sub_le_iff_le_add.mpr low).trans (card_le_card ?_)
    intro y hy
    refine mem_filter.mpr ⟨(mem_filter.mp hy).1, fun j => ?_⟩
    by_cases h : A j k = 0
    · have eq := (row_update A x j k y (x k)).mpr (by rw [h, zero_mul, zero_mul])
      rw [eq, update_eq_self]
      exact (mem_filter.mp hx).2 j (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact (mem_filter.mp hy).2 j (mem_filter.mpr ⟨mem_univ _,h⟩)
  have count : U.card * (4 - T.card) ≤ 4 * ((cube a).filter good).card := by
    rw [← update_sum a k good]
    have total := Finset.sum_le_sum extend
    rw [sum_const, smul_eq_mul] at total
    exact total.trans (sum_le_sum_of_subset (filter_subset _ _))
  rw [witness_card]
  change 24 ≤ ((cube a).filter good).card
  have : T.card = 1 ∨ T.card = 2 := by omega
  rcases this with h|h <;> rw [h] at count <;> norm_num at count <;> omega

/-- The order-three assertion for every invertible matrix and all offsets. -/
theorem lower_three (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 3) (hA : IsUnit A.det) :
    24 ≤ Nat.card {x // passes A a b x} := by
  by_cases hd : ∀ i j, A i j ≠ 0
  · have bound := restrictions univ (cube a) (fun i x => A.mulVec x i = b i)
      13 (fun i _ => dense A a b n i (hd i))
    rw [cube_size a n, card_univ, n] at bound
    simp only [mem_univ, forall_const] at bound
    rw [witness_card]
    exact (by decide : 24 ≤ 64 - 3*13).trans (Nat.sub_le_iff_le_add.mpr bound)
  · push Not at hd
    obtain ⟨i,k,hi⟩ := hd
    exact sparse_column A a b n ((Matrix.isUnit_iff_isUnit_det A).mpr hA) k i hi

#print axioms lower_three

/-! ## Counting on the four-dimensional grid -/

private lemma cube_four (a : I → Five) (n : Fintype.card I = 4) :
    (cube a).card = 256 := by
  simp [cube, Fintype.card_piFinset, card_erase_of_mem, ZMod.card, n]

private lemma small_hit (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (i : I) (hn : A i ≠ 0) :
    ((cube a).filter fun x => A.mulVec x i = b i).card ≤ 64 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  have h := update_sum a k (fun x => A.mulVec x i = b i)
  have e := sum_le_sum (s := cube a) fun x _ => one_value A x b i k hk (univ.erase (a k))
  rw [h, sum_const, cube_four a n] at e
  norm_num at e
  omega

/-- Fixing one coordinate reduces the count for a row with at least
three nonzero entries to the preceding three-variable calculation. -/
private lemma three_active (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (i k : I) (hn : ∀ j, j ≠ k → A i j ≠ 0) :
    ((cube a).filter fun x => A.mulVec x i = b i).card ≤ 52 := by
  let E : Finset I := univ.erase k
  have ne : E.card = 3 := by simp [E, card_erase_of_mem, n]
  have hE : Fintype.card E = 3 := by rw [Fintype.card_coe,ne]
  obtain ⟨q⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  let f := fun j : E => a j
  let R : Matrix E E Five := Matrix.of fun _ j => A i j
  let F (t : Five) := (cube f).filter fun x => R.mulVec x q = b i - A i k * t
  have hb (t : Five) : (F t).card ≤ 13 :=
    dense R f (fun _ => b i - A i k * t) hE q (fun j => hn _ (mem_erase.mp j.property).1)
  let p (x : I → Five) : Σ _ : Five, (E → Five) := ⟨x k, fun j => x j⟩
  have hinj : Injective p := by
    intro x y he
    funext j
    by_cases h : j = k
    · subst j
      exact congrArg Sigma.fst he
    · let z : E := ⟨j,mem_erase.mpr ⟨h,mem_univ j⟩⟩
      exact congrArg (fun w : Σ _ : Five, (E → Five) => w.2 z) he
  have sz : ((univ.erase (a k)).sigma F).card ≤ 52 := by
    rw [card_sigma]
    exact (sum_le_sum (fun t _ => hb t)).trans (by
      simp [card_erase_of_mem, ZMod.card])
  refine (card_le_card_of_injOn p ?_ hinj.injOn).trans sz
  intro x hx
  have ha := (mem_cube _ _).mp (mem_filter.mp hx).1
  have he := (mem_filter.mp hx).2
  refine mem_sigma.mpr ⟨mem_erase.mpr ⟨ha k,mem_univ _⟩, mem_filter.mpr ⟨
    (mem_cube _ _).mpr (fun j => ha j), ?_⟩⟩
  change ∑ j : E, A i j * x j = b i - A i k * x k
  change ∑ j, A i j * x j = b i at he
  rw [← add_sum_erase _ _ (mem_univ k)] at he
  rw [eq_sub_iff_add_eq, add_comm, ← he]
  congr 1
  exact sum_attach E (fun j => A i j * x j)

private lemma matching (A : Matrix I I Five) (ha : IsUnit A.det) :
    ∃ σ : Equiv.Perm I, ∀ j, A (σ j) j ≠ 0 := by
  by_contra! h
  apply ha.ne_zero
  rw [Matrix.det_apply]
  apply sum_eq_zero
  intro σ _
  obtain ⟨j,hj⟩ := h σ
  rw [prod_eq_zero (f := fun u => A (σ u) u) (mem_univ j) hj, smul_zero]

private def room (A : Matrix I I Five) (a b : I → Five) (R : Finset I) : Finset (I → Five) :=
  (cube a).filter (fun x => ∀ j ∈ R, A.mulVec x j ≠ b j)

private lemma full_room (A : Matrix I I Five) (a b : I → Five) :
    (room A a b univ).card = Nat.card {x // passes A a b x} := by
  rw [witness_card]
  simp only [room, mem_univ, forall_const]

private def idle (A : Matrix I I Five) (R : Finset I) (k : I) :=
  R.filter (fun j => A j k = 0)

/-- A test independent of coordinate k is valid at every setting of k. -/
private lemma idle_stays (A : Matrix I I Five) (x : I → Five) (j k : I)
    (hj : A j k = 0) (t : Five) :
    A.mulVec (update x k t) j = A.mulVec x j := by
  have h := (row_update A x j k t (x k)).mpr (by rw [hj,zero_mul,zero_mul])
  rwa [update_eq_self] at h

private lemma crude (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (hA : IsUnit A.det) (R : Finset I) :
    256 ≤ (room A a b R).card + R.card*64 := by
  rw [← cube_four a n]
  have hu := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  exact restrictions R (cube a) (fun j x => A.mulVec x j = b j) 64
    fun j _ => small_hit A a b n j ((Matrix.linearIndependent_rows_of_isUnit hu).ne_zero j)

/-- Leave k until last. Count each completed vector four times by varying
the previous value at k. Each remaining test excludes at most one value. -/
private lemma leave_last (A : Matrix I I Five) (a b : I → Five) (R : Finset I) (k : I) :
    (room A a b (idle A R k)).card * (4 - (R.card - (idle A R k).card)) ≤
    4 * (room A a b R).card := by
  let S := idle A R k
  let T := R.filter (fun j => A j k ≠ 0)
  have sizes : S.card + T.card = R.card := card_filter_add_card_filter_not (fun j => A j k = 0)
  let U := room A a b S
  let P (x : I → Five) := ∀ j ∈ R, A.mulVec x j ≠ b j
  have low (x) (hx : x ∈ U) :
      4 - T.card ≤ ((univ.erase (a k)).filter (fun y => P (update x k y))).card := by
    have m := restrictions T (univ.erase (a k)) (fun j y => A.mulVec (update x k y) j = b j)
      1 (fun j hj => one_value A x b j k (mem_filter.mp hj).2 _)
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, mul_one] at m
    refine (Nat.sub_le_iff_le_add.mpr m).trans (card_le_card ?_)
    intro y hy
    refine mem_filter.mpr ⟨(mem_filter.mp hy).1, fun j hj => ?_⟩
    by_cases h : A j k = 0
    · rw [idle_stays _ _ _ _ h]
      exact (mem_filter.mp hx).2 j (mem_filter.mpr ⟨hj,h⟩)
    · exact (mem_filter.mp hy).2 j (mem_filter.mpr ⟨hj,h⟩)
  change U.card * (4 - (R.card - S.card)) ≤ 4 * ((cube a).filter P).card
  rw [← update_sum a k P, show R.card - S.card = T.card by omega]
  have total := sum_le_sum low
  rw [sum_const, smul_eq_mul] at total
  exact total.trans (sum_le_sum_of_subset (filter_subset _ _))

/-- Three independent tests leave at least 96 points of the four-cube. -/
private lemma three_tests (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (hA : IsUnit A.det) (R : Finset I) (r : R.card = 3) :
    96 ≤ (room A a b R).card := by
  by_cases h : ∃ k, 0 < (idle A R k).card ∧ (idle A R k).card < 3
  · obtain ⟨k,p,q⟩ := h
    have bound := leave_last A a b R k
    have c := crude A a b n hA (idle A R k)
    have d : (idle A R k).card = 1 ∨ (idle A R k).card = 2 := by omega
    rcases d with hd|hd <;> rw [r,hd] at bound <;> norm_num at bound <;> omega
  obtain ⟨σ,hσ⟩ := matching A hA
  have : ∃ z, z ∉ R := by
    by_contra! he
    have hr : R = univ := eq_univ_of_forall he
    rw [hr,card_univ,n] at r
    contradiction
  obtain ⟨z,hz⟩ := this
  have hr : R = univ.erase z := eq_of_subset_of_card_le
    (fun i hi => mem_erase.mpr ⟨by rintro rfl; exact hz hi, mem_univ _⟩)
    (by rw [r,card_erase_of_mem (mem_univ _),card_univ,n])
  have active (i) (hi : i ∈ R) (j) (hj : j ≠ σ.symm z) : A i j ≠ 0 := by
    intro hzero
    have pos : 0 < (idle A R j).card := card_pos.mpr
      ⟨i,mem_filter.mpr ⟨hi,hzero⟩⟩
    have hs : idle A R j ⊆ R := filter_subset _ _
    have same : idle A R j = R :=
      eq_of_subset_of_card_le hs (by rw [r]; exact le_of_not_gt (fun he => h ⟨j,pos,he⟩))
    have H : σ j ∈ idle A R j := by
      rw [same,hr]
      refine mem_erase.mpr ⟨fun he => hj ?_, mem_univ _⟩
      rw [← he, σ.symm_apply_apply]
    exact hσ j (mem_filter.mp H).2
  have u := restrictions R (cube a) (fun i x => A.mulVec x i = b i)
    52 (fun i hi => three_active A a b n i (σ.symm z) (active i hi))
  rw [cube_four a n,r] at u
  exact (by decide : 96 ≤ 256 - 3*52).trans (Nat.sub_le_iff_le_add.mpr u)

/-- If setting coordinate k leaves P unchanged, a bijective scalar test f
can be counted exactly. The only missed value comes from the excluded input. -/
private lemma fiber (a : I → Five) (k : I)
    (P : (I → Five) → Prop) [DecidablePred P]
    (inv : ∀ x t, P (update x k t) ↔ P x) (f : (I → Five) → Five) (b : Five)
    (inj : ∀ x, Injective fun t => f (update x k t)) :
    4 * (((cube a).filter P).filter fun x => f x = b).card +
      (((cube a).filter P).filter fun x => f (update x k (a k)) = b).card =
      ((cube a).filter P).card := by
  have all (x : I → Five) :
      (univ.filter fun t => f (update x k t) = b).card = 1 := by
    obtain ⟨t,ht⟩ := (Finite.surjective_of_injective (inj x)) b
    apply card_eq_one.mpr
    refine ⟨t, ?_⟩
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hu => inj x (hu.trans ht.symm), by rintro rfl; exact ht⟩
  rw [filter_filter, filter_filter, ← update_sum a k (fun x => P x ∧ f x = b),
    card_filter (fun x => P x ∧ f (update x k (a k)) = b), card_filter P, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases hx : P x
  · have cnt := all x
    rw [card_filter, ← add_sum_erase _ _ (mem_univ (a k))] at cnt
    simpa only [card_filter, inv, hx, true_and, if_true, add_comm] using cnt
  · simp [inv, hx]

private lemma row_inj (A : Matrix I I Five) (i k : I) (h : A i k ≠ 0)
    (x : I → Five) : Injective fun t => A.mulVec (update x k t) i := by
  intro t u e
  exact mul_left_cancel₀ h ((row_update A x i k t u).mp e)

/-- A form active in the two reserved coordinates excludes one quarter
of the choices at most. Activity in a third coordinate forces a saving. -/
private lemma row_saving (A : Matrix I I Five) (a : I → Five) (r i k l m : I)
    (b : I → Five) (n : Fintype.card I = 4)
    (hkl : k ≠ l) (hmk : m ≠ k) (hml : m ≠ l)
    (hn : A r ≠ 0) (hrk : A r k = 0) (hrl : A r l = 0)
    (hik : A i k ≠ 0) (hil : A i l ≠ 0) :
    let U := (cube a).filter (fun x => A.mulVec x r ≠ b r)
    4 * (U.filter fun x => A.mulVec x i = b i).card +
      (if A i m ≠ 0 then 32 else 0) ≤ U.card := by
  let P := fun x => A.mulVec x r ≠ b r
  let U := (cube a).filter P
  let f := fun x : I → Five => A.mulVec (update x k (a k)) i
  let g := fun x : I → Five => f (update x l (a l))
  have h1 := fiber a k P (by intro x t; simp only [P, idle_stays _ _ _ _ hrk])
    (fun x => A.mulVec x i) (b i) (row_inj A i k hik)
  have h2 := fiber a l P (by intro x t; simp only [P, idle_stays _ _ _ _ hrl]) f (b i) (by
    intro x
    simp only [f, update_comm hkl.symm]
    exact row_inj A i l hil _)
  change 4 * (U.filter fun x => A.mulVec x i = b i).card +
    (if A i m ≠ 0 then 32 else 0) ≤ U.card
  rw [← h1]
  apply Nat.add_le_add_left
  split_ifs with him
  · have h3 := fiber a m (fun _ => True) (by intros; rfl) g (b i) (by
      intro x
      simp only [g,f, update_comm hml, update_comm hmk]
      exact row_inj A i m him _)
    rw [filter_true, cube_four a n] at h3
    have small : (U.filter fun x => g x = b i).card ≤ 64 := by
      refine (card_le_card (filter_subset_filter _ (show U ⊆ cube a from filter_subset _ _))).trans ?_
      omega
    have large : 192 ≤ U.card := by
      have cap := small_hit A a b n r hn
      have add := card_filter_add_card_filter_not (s := cube a) (fun x => A.mulVec x r = b r)
      change _ + U.card = _ at add
      rw [cube_four a n] at add
      omega
    change 4 * (U.filter fun x => f x = b i).card +
      (U.filter fun x => g x = b i).card = U.card at h2
    change 32 ≤ (U.filter fun x => f x = b i).card
    omega
  · exact Nat.zero_le _

private lemma costs {J : Type} [DecidableEq J] (s : Finset I) (t : Finset J)
    (P : I → J → Prop) [∀ i, DecidablePred (P i)] :
    t.card ≤ (t.filter fun x => ∀ i ∈ s, ¬ P i x).card + ∑ i ∈ s, (t.filter (P i)).card := by
  let B := s.biUnion (fun i => t.filter (P i))
  let G := t.filter fun x => ∀ i ∈ s, ¬ P i x
  have sub : t ⊆ G ∪ B := by
    intro x hx
    by_cases h : ∀ i ∈ s, ¬ P i x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · push Not at h
      obtain ⟨i,hi,p⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,p⟩⟩)
  exact (card_le_card sub).trans ((card_union_le G B).trans (Nat.add_le_add_left card_biUnion_le _))

/-- In a matrix with at most one zero per column, a row with two zeros
yields the exact target by the two reserved coordinates calculation. -/
private theorem sparse_row (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (hA : IsUnit A.det)
    (wide : ∀ k, (idle A univ k).card ≤ 1)
    (r k l : I) (hkl : k ≠ l) (hrk : A r k = 0) (hrl : A r l = 0) :
    64 ≤ Nat.card {x // passes A a b x} := by
  let U := (cube a).filter fun x => A.mulVec x r ≠ b r
  let S := univ.erase r
  have sc : S.card = 3 := by simp [S, card_erase_of_mem, n]
  have hn := (Matrix.linearIndependent_rows_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det A).mpr hA)).ne_zero r
  have large : 192 ≤ U.card := by
    have cap := small_hit A a b n r hn
    have add := card_filter_add_card_filter_not (s := cube a) (fun x => A.mulVec x r = b r)
    change _ + U.card = _ at add
    rw [cube_four a n] at add
    omega
  have act (i : I) (hi : i ∈ S) (j : I) (hj : A r j = 0) : A i j ≠ 0 := by
    intro h
    exact (mem_erase.mp hi).1 (card_le_one.mp (wide j)
      i (mem_filter.mpr ⟨mem_univ _,h⟩) r (mem_filter.mpr ⟨mem_univ _,hj⟩))
  have pos : 0 < ((univ.erase k).erase l).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hkl.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,n]
    decide
  obtain ⟨m,hm⟩ := card_pos.mp pos
  obtain ⟨hml,hm'⟩ := mem_erase.mp hm
  have hmk := (mem_erase.mp hm').1
  have savings : 2 ≤ (S.filter fun i => A i m ≠ 0).card := by
    have h0 : (S.filter fun i => A i m = 0).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ (subset_univ S))).trans (wide m)
    have h := card_filter_add_card_filter_not (s := S) (fun i => A i m = 0)
    change _ + (S.filter fun i => A i m ≠ 0).card = _ at h
    omega
  let hit := fun i x => A.mulVec x i = b i
  have total := sum_le_sum (s := S) fun i hi =>
    row_saving A a r i k l m b n hkl hmk hml hn hrk hrl (act i hi k hrk) (act i hi l hrl)
  have add : ∑ i ∈ S, (if A i m ≠ 0 then 32 else 0 : ℕ) =
      (S.filter fun i => A i m ≠ 0).card * 32 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
  change ∑ i ∈ S, (4*(U.filter (hit i)).card + (if A i m ≠ 0 then 32 else 0)) ≤
    ∑ _i ∈ S, U.card at total
  rw [sum_add_distrib, ← mul_sum, add, sum_const, smul_eq_mul, sc] at total
  have h := costs S U hit
  have eq : U.filter (fun x => ∀ i ∈ S, ¬ hit i x) =
      (cube a).filter (fun x => ∀ i, A.mulVec x i ≠ b i) := by
    ext x
    simp only [U, S, hit, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨⟨g,v⟩,w⟩
      exact ⟨g, fun i => if h : i = r then h.symm ▸ v else w i h⟩
    · rintro ⟨g,w⟩
      exact ⟨⟨g,w r⟩, fun i _ => w i⟩
  rw [eq, ← witness_card] at h
  omega

private theorem few_active (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (hA : IsUnit A.det)
    (k : I) (hk : 2 ≤ (idle A univ k).card) : 64 ≤ Nat.card {x // passes A a b x} := by
  let S := idle A univ k
  obtain ⟨σ,hσ⟩ := matching A hA
  have ss : S.card < 4 := by
    rw [← n, ← card_univ]
    apply card_lt_card
    refine ⟨subset_univ _,fun e => ?_⟩
    exact hσ k (mem_filter.mp (e (mem_univ (σ k)))).2
  have ext := leave_last A a b univ k
  rw [full_room, card_univ,n] at ext
  change (room A a b S).card * (4 - (4 - S.card)) ≤ _ at ext
  have cases : S.card = 2 ∨ S.card = 3 := by change 2 ≤ S.card at hk; omega
  rcases cases with h|h
  · have size := crude A a b n hA S
    rw [h] at size ext
    norm_num at size ext
    omega
  · have size := three_tests A a b n hA S h
    rw [h] at ext
    norm_num at ext
    omega

private def thick (A : Matrix I I Five) : Prop :=
  ∀ r i j, i ≠ j → A r i = 0 → A r j ≠ 0

omit [DecidableEq I] in
private lemma row_pivot (A : Matrix I I Five) (h : thick A) (r : I) :
    ∃ k, ∀ j, j ≠ k → A r j ≠ 0 := by
  by_cases e : ∃ k, A r k = 0
  · obtain ⟨k,hk⟩ := e
    exact ⟨k,fun j hj => h r k j hj.symm hk⟩
  · exact ⟨r,fun j _ hz => e ⟨j,hz⟩⟩

private lemma free_pivot (A : Matrix I I Five) (h : thick A) (n : Fintype.card I = 4)
    (r : I) (H : Finset I) (size : H.card = 2) :
    ∃ k, k ∉ H ∧ A r k ≠ 0 := by
  obtain ⟨j,hj⟩ := row_pivot A h r
  have e : 0 < (univ \ insert j H).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,n]
    have := card_insert_le j H
    omega
  obtain ⟨k,hk⟩ := card_pos.mp e
  have p := (mem_sdiff.mp hk).2
  exact ⟨k,fun x => p (mem_insert_of_mem x), hj k (by rintro rfl; exact p (mem_insert_self _ _))⟩

/-- The 25 vectors with two specified output coordinates form a plane.
A nonconstant affine test excludes at most five of them. -/
private lemma slice_loss (A : Matrix I I Five) (Y : Finset (I → Five)) (size : Y.card = 25)
    (r k : I) (h : A r k ≠ 0) (c : Five)
    (free : ∀ y ∈ Y, ∀ t, update y k t ∈ Y) :
    (Y.filter fun y => A.mulVec y r = c).card ≤ 5 := by
  let X := Y.filter fun y => A.mulVec y r = c
  let fill (p : (I → Five) × Five) := update p.1 k p.2
  have e : (X ×ˢ (univ : Finset Five)).card ≤ Y.card := by
    apply card_le_card_of_injOn fill
    · intro p hp
      exact free _ (mem_filter.mp (mem_product.mp hp).1).1 _
    · rintro ⟨x,t⟩ hx ⟨y,u⟩ hy he
      change update x k t = update y k u at he
      have ht := congrFun he k
      rw [update_self, update_self] at ht
      have ex : A.mulVec x r = c := (mem_filter.mp (mem_product.mp hx).1).2
      have ey : A.mulVec y r = c := (mem_filter.mp (mem_product.mp hy).1).2
      have hk : x k = y k := by
        apply row_inj A r k h (update x k t)
        change A.mulVec (update (update x k t) k (x k)) r =
          A.mulVec (update (update x k t) k (y k)) r
        rw [update_idem, update_eq_self, he, update_idem, update_eq_self, ex,ey]
      have same := congrArg (fun z : I → Five => update z k (x k)) he
      simp only [update_idem, update_eq_self] at same
      rw [hk, update_eq_self] at same
      exact Prod.ext same ht
  rw [card_product, card_univ, ZMod.card, size] at e
  change X.card ≤ 5
  omega

private lemma two_fixed (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (hA : IsUnit A.det) (h : thick A⁻¹)
    (i j : I) (different : j ≠ i) :
    5 ≤ ((cube a).filter fun x => A.mulVec x i = b i ∧ A.mulVec x j = b j).card := by
  let H : Finset I := {i,j}
  have size : H.card = 2 := by simp [H, different.symm]
  let Y : Finset (I → Five) := Fintype.piFinset fun t =>
    if t ∈ H then {b t} else univ
  have mem (y : I → Five) : y ∈ Y ↔ ∀ t ∈ H, y t = b t := by
    simp only [Y, Fintype.mem_piFinset]
    apply forall_congr'
    intro t
    by_cases ht : t ∈ H <;> simp [ht]
  have cy : Y.card = 25 := by
    have val (t : I) :
        (if t ∈ H then ({b t} : Finset Five) else univ).card =
        if t ∉ H then 5 else 1 := by
      by_cases ht : t ∈ H <;> simp [ht,ZMod.card]
    have comp : (univ.filter (fun t => t ∉ H)) = univ \ H := by ext; simp
    simp only [Y, Fintype.card_piFinset,val]
    rw [← prod_filter,comp,prod_const,card_sdiff_of_subset (subset_univ _),card_univ,n,size]
    rfl
  have cut (r : I) : (Y.filter fun y => (A⁻¹).mulVec y r = a r).card ≤ 5 := by
    obtain ⟨k,hk,hn⟩ := free_pivot A⁻¹ h n r H size
    apply slice_loss A⁻¹ Y cy r k hn
    intro y hy u
    refine (mem _).mpr (fun t ht => ?_)
    rw [update_of_ne (show t ≠ k from fun h => hk (h ▸ ht))]
    exact (mem y).mp hy t ht
  have low := restrictions univ Y (fun r y => (A⁻¹).mulVec y r = a r) 5
    (fun r _ => cut r)
  rw [cy,card_univ,n] at low
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (A.isUnit_nonsing_inv_det hA)
  refine ((by decide : 5 ≤ 25 - 4*5).trans (Nat.sub_le_iff_le_add.mpr low)).trans ?_
  apply card_le_card_of_injOn (A⁻¹).mulVec _ (Matrix.mulVec_injective_of_isUnit hu).injOn
  intro y hy
  obtain ⟨hy,hx⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨(mem_cube _ _).mpr (fun r => hx r (mem_univ _)), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  exact ⟨(mem y).mp hy _ (by simp [H]), (mem y).mp hy _ (by simp [H])⟩

private lemma pairs (s : Finset I) :
    s.card * (s.card - 1) =
    ∑ i, ∑ j ∈ univ.erase i, (if i ∈ s ∧ j ∈ s then 1 else 0 : ℕ) := by
  have each (i : I) :
      ∑ j ∈ univ.erase i, (if i ∈ s ∧ j ∈ s then 1 else 0 : ℕ) =
      if i ∈ s then s.card - 1 else 0 := by
    by_cases hi : i ∈ s
    · have filt : (univ.erase i).filter (fun j => j ∈ s) = s.erase i := by
        ext j
        simp [and_comm]
      simp only [hi, true_and, if_true, ← card_filter, filt, card_erase_of_mem hi]
    · simp [hi]
  have filt : univ.filter (fun i => i ∈ s) = s := by ext; simp
  simp only [each]
  rw [← sum_filter, filt, sum_const, smul_eq_mul]

private def failures (A : Matrix I I Five) (b x : I → Five) :=
  univ.filter (fun i => A.mulVec x i = b i)

private lemma single_total (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (h : thick A) :
    ∑ x ∈ cube a, (failures A b x).card ≤ 208 := by
  simp only [failures,card_filter]
  rw [sum_comm]
  have ht (i) : ((cube a).filter fun x => A.mulVec x i = b i).card ≤ 52 := by
    obtain ⟨k,hk⟩ := row_pivot A h i
    exact three_active A a b n i k hk
  simp only [← card_filter]
  exact (sum_le_sum (s := univ) fun i _ => ht i).trans (by simp [n])

private lemma pair_total (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (hA : IsUnit A.det) (h : thick A⁻¹) :
    60 ≤ ∑ x ∈ cube a, (failures A b x).card * ((failures A b x).card - 1) := by
  simp only [pairs,failures,mem_filter,mem_univ,true_and]
  rw [sum_comm]
  have per (i : I) :
      15 ≤ ∑ x ∈ cube a, ∑ j ∈ univ.erase i,
        (if A.mulVec x i = b i ∧ A.mulVec x j = b j then 1 else 0 : ℕ) := by
    rw [sum_comm]
    simp only [← card_filter]
    have t := sum_le_sum (s := univ.erase i)
      (fun j hj => two_fixed A a b n hA h i j (mem_erase.mp hj).1)
    exact (by simp [card_erase_of_mem,n] : 15 ≤ ∑ _j ∈ univ.erase i, 5).trans t
  have t := sum_le_sum (s := univ) (fun i _ => per i)
  exact (by simp [n] : 60 ≤ ∑ _i : I, 15).trans t

omit [DecidableEq I] in
/-- A point failing r tests contributes r(r-1) ordered pairs of failures.
At four failures the image must be the single vector b. -/
private lemma pointwise (A : Matrix I I Five) (b x : I → Five)
    (n : Fintype.card I = 4) :
    3 + (failures A b x).card * ((failures A b x).card - 1) ≤
      3 * (if ∀ i, A.mulVec x i ≠ b i then 1 else 0) +
      3 * (failures A b x).card + 3 * (if A.mulVec x = b then 1 else 0) := by
  let s := failures A b x
  have le : s.card ≤ 4 := (card_le_univ _).trans n.le
  by_cases lo : s.card = 0
  · have pass : ∀ i, A.mulVec x i ≠ b i := by
      intro i hi
      have hs : i ∈ s := mem_filter.mpr ⟨mem_univ _, hi⟩
      exact (ne_of_gt (card_pos.mpr ⟨i,hs⟩)) lo
    change (failures A b x).card = 0 at lo
    rw [lo, if_pos pass]
    omega
  by_cases high : s.card = 4
  · have all : s = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,n,high])
    have eq : A.mulVec x = b := by
      funext i
      have hi : i ∈ s := all.symm ▸ mem_univ _
      exact (mem_filter.mp hi).2
    change (failures A b x).card = 4 at high
    rw [high, if_pos eq]
    omega
  have c : (failures A b x).card = 1 ∨ (failures A b x).card = 2 ∨
      (failures A b x).card = 3 := by change s.card = _ ∨ s.card = _ ∨ s.card = _; omega
  rcases c with h|h|h <;> rw [h] <;> omega

private lemma both_thick (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (hA : IsUnit A.det)
    (h : thick A) (g : thick A⁻¹) :
    67 ≤ Nat.card {x // passes A a b x} := by
  have s := single_total A a b n h
  have p := pair_total A a b n hA g
  have q : ((cube a).filter fun x => A.mulVec x = b).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have t := sum_le_sum (s := cube a) fun x _ => pointwise A b x n
  simp only [sum_add_distrib, sum_const, smul_eq_mul, cube_four a n,
    ← mul_sum, ← card_filter] at t
  rw [witness_card]
  omega

private theorem not_thick (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (hA : IsUnit A.det) (h : ¬ thick A) :
    64 ≤ Nat.card {x // passes A a b x} := by
  by_cases wide : ∀ k, (idle A univ k).card ≤ 1
  · unfold thick at h
    push Not at h
    obtain ⟨r,k,l,hkl,hk,hl⟩ := h
    exact sparse_row A a b n hA wide r k l hkl hk hl
  · push Not at wide
    obtain ⟨k,hk⟩ := wide
    exact few_active A a b n hA k hk

/-- The four-dimensional lower bound holds for every choice of offsets.
The inverse interchanges the input and output roles. -/
theorem lower_four (A : Matrix I I Five) (a b : I → Five)
    (n : Fintype.card I = 4) (hA : IsUnit A.det) :
    64 ≤ Nat.card {x // passes A a b x} := by
  by_cases h : thick A
  · by_cases g : thick A⁻¹
    · exact (by decide : 64 ≤ 67).trans (both_thick A a b n hA h g)
    have hi := A.isUnit_nonsing_inv_det hA
    have lower := not_thick A⁻¹ b a n hi g
    rw [witness_card] at lower ⊢
    refine lower.trans (card_le_card_of_injOn (A⁻¹).mulVec ?_
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hi)).injOn)
    intro y hy
    obtain ⟨cy,ey⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨(mem_cube a _).mpr ey, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
    exact (mem_cube b _).mp cy
  · exact not_thick A a b n hA h

#print axioms lower_four

end AJT.Blocks
