import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

/-! Upper sums of a coefficient table. For a multilinear polynomial
the coefficients after complementing all inputs are these sums with
a sign depending only on the row. The proof works for integer tables. -/
namespace CubeTree.Shadow
open Finset
variable {I : Type} [DecidableEq I]

abbrev Family (I : Type) := Finset (Finset I)
abbrev Coeff (I : Type) := Finset I → ℤ

def upper (V : Finset I) (a : Coeff I) (R : Finset I) : ℤ :=
  ∑ T ∈ V.powerset, if R ⊆ T then a T else 0

def lo (V : Finset I) (A : Family I) := V.powerset.filter (· ∈ A)
def hi (V : Finset I) (i : I) (A : Family I) := V.powerset.filter (fun T => insert i T ∈ A)

structure Basis (V : Finset I) (D : Family I → Family I) : Prop where
  sub : ∀ A, A ⊆ V.powerset → D A ⊆ V.powerset
  size : ∀ A, A ⊆ V.powerset → (D A).card = A.card
  mono : ∀ A B, A ⊆ B → B ⊆ V.powerset → D A ⊆ D B
  down : ∀ A, A ⊆ V.powerset → ∀ T ∈ D A, ∀ R ⊆ T, R ∈ D A
  detects : ∀ A, A ⊆ V.powerset → ∀ a : Coeff I,
    (∀ T ∈ V.powerset, T ∉ A → a T = 0) →
    (∀ R ∈ D A, upper V a R = 0) → ∀ T ∈ V.powerset, a T = 0

variable {V : Finset I} {i : I} {A B : Family I}

omit [DecidableEq I] in
lemma absent (h : i ∉ V) (sub : A ⊆ V.powerset) {T : Finset I} (t : T ∈ A) :
    i ∉ T := fun e => h (mem_powerset.mp (sub t) e)

lemma split_disjoint (h : i ∉ V) (sub : A ⊆ V.powerset) (B : Family I) :
    Disjoint A (B.image (insert i)) := by
  refine disjoint_left.mpr ?_
  intro T ha hb
  obtain ⟨R,_,rfl⟩ := mem_image.mp hb
  exact absent h sub ha (mem_insert_self _ _)

lemma split_injective (h : i ∉ V) (sub : A ⊆ V.powerset) :
    Set.InjOn (fun u : Finset I => insert i u) (↑A : Set (Finset I)) := by
  intro X hx Y hy e
  have m := congrArg (fun R : Finset I => R.erase i) e
  simpa only [erase_insert (absent h sub hx),erase_insert (absent h sub hy)] using m

lemma recover_slices (sub : A ⊆ (insert i V).powerset) :
    A = lo V A ∪ (hi V i A).image (insert i) := by
  ext T
  constructor
  · intro h
    have t := sub h
    rw [powerset_insert] at t
    rcases mem_union.mp t with l|r
    · exact mem_union_left _ (mem_filter.mpr ⟨l,h⟩)
    · obtain ⟨U,u,rfl⟩ := mem_image.mp r
      exact mem_union_right _ (mem_image.mpr ⟨U,mem_filter.mpr ⟨u,h⟩,rfl⟩)
  · intro h
    rcases mem_union.mp h with l|r
    · exact (mem_filter.mp l).2
    · obtain ⟨U,u,rfl⟩ := mem_image.mp r
      exact (mem_filter.mp u).2

lemma slice_size (h : i ∉ V) (sub : A ⊆ (insert i V).powerset) :
    A.card = (lo V A).card + (hi V i A).card := by
  calc
    _ = (lo V A ∪ (hi V i A).image (insert i)).card := congrArg card (recover_slices sub)
    _ = _ := by
      unfold lo hi
      rw [card_union_of_disjoint (split_disjoint h (filter_subset _ _) _),
          card_image_of_injOn (split_injective h (filter_subset _ _))]

lemma drop_both (h : i ∉ V) {R T : Finset I} (hr : R ∈ V.powerset) :
    R ⊆ insert i T ↔ R ⊆ T := by
  refine ⟨fun sub j hj => ?_, fun sub => sub.trans (subset_insert _ _)⟩
  rcases mem_insert.mp (sub hj) with rfl|x
  · exact (h (mem_powerset.mp hr hj)).elim
  · exact x

lemma split_sum (h : i ∉ V) (a : Coeff I) {R : Finset I} (hr : R ∈ V.powerset) :
    upper (insert i V) a R = upper V (fun T => a T + a (insert i T)) R := by
  unfold upper
  rw [powerset_insert, sum_union (split_disjoint h (Subset.refl _) _),
      sum_image (split_injective h (Subset.refl _)), ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  simp only [drop_both h hr]
  split <;> simp

lemma split_top (h : i ∉ V) (a : Coeff I) {R : Finset I} (hr : R ∈ V.powerset) :
    upper (insert i V) a (insert i R) = upper V (fun T => a (insert i T)) R := by
  unfold upper
  rw [powerset_insert, sum_union (split_disjoint h (Subset.refl _) _),
      sum_image (split_injective h (Subset.refl _)), ← sum_add_distrib]
  refine sum_congr rfl fun T ht => ?_
  have e : i ∉ T := fun u => h (mem_powerset.mp ht u)
  simp only [insert_subset_iff,e, false_and, if_false,zero_add,mem_insert_self,true_and,
    drop_both h hr]

def extend (V : Finset I) (i : I) (D : Family I → Family I) (A : Family I) : Family I :=
  D (lo V A ∪ hi V i A) ∪ (D (lo V A ∩ hi V i A)).image (insert i)

lemma left_sub (V : Finset I) (i : I) (A : Family I) :
    lo V A ∪ hi V i A ⊆ V.powerset :=
  union_subset (filter_subset _ _) (filter_subset _ _)

lemma right_sub (V : Finset I) (i : I) (A : Family I) :
    lo V A ∩ hi V i A ⊆ V.powerset :=
  inter_subset_union.trans (left_sub V i A)

lemma extend_detects (h : i ∉ V) (D : Family I → Family I) (b : Basis V D)
    (a : Coeff I) (supp : ∀ T ∈ (insert i V).powerset, T ∉ A → a T = 0)
    (zero : ∀ R ∈ extend V i D A, upper (insert i V) a R = 0) :
    ∀ T ∈ (insert i V).powerset, a T = 0 := by
  have small (T : Finset I) (ht : T ∈ V.powerset) : T ∈ (insert i V).powerset :=
    mem_powerset.mpr ((mem_powerset.mp ht).trans (subset_insert _ _))
  have big (T : Finset I) (ht : T ∈ V.powerset) : insert i T ∈ (insert i V).powerset :=
    mem_powerset.mpr (insert_subset_insert _ (mem_powerset.mp ht))
  have left : ∀ T ∈ V.powerset, a T + a (insert i T) = 0 := by
    refine b.detects _ (left_sub V i A) (fun T => a T + a (insert i T)) ?_ ?_
    · intro T ht bad
      have f : T ∉ A := fun e => bad (mem_union_left _ (mem_filter.mpr ⟨ht,e⟩))
      have g : insert i T ∉ A := fun e => bad (mem_union_right _ (mem_filter.mpr ⟨ht,e⟩))
      simp [supp _ (small T ht) f,supp _ (big T ht) g]
    · intro R hr
      rw [← split_sum h a (b.sub _ (left_sub V i A) hr)]
      exact zero _ (mem_union_left _ hr)
  have right : ∀ T ∈ V.powerset, a (insert i T) = 0 := by
    refine b.detects _ (right_sub V i A) (fun T => a (insert i T)) ?_ ?_
    · intro T ht bad
      by_cases e : T ∈ A
      · apply supp _ (big T ht)
        exact fun f => bad (mem_inter.mpr ⟨mem_filter.mpr ⟨ht,e⟩,mem_filter.mpr ⟨ht,f⟩⟩)
      · have ht' := left T ht
        simpa [supp _ (small T ht) e] using ht'
    · intro R hr
      rw [← split_top h a (b.sub _ (right_sub V i A) hr)]
      exact zero _ (mem_union_right _ (mem_image_of_mem _ hr))
  intro T ht
  rw [powerset_insert] at ht
  rcases mem_union.mp ht with l|r
  · simpa [right T l] using left T l
  · obtain ⟨U,hu,rfl⟩ := mem_image.mp r
    exact right U hu

lemma extend_basis (h : i ∉ V) (D : Family I → Family I) (b : Basis V D) :
    Basis (insert i V) (extend V i D) := by
  constructor
  · intro A _ T t
    rw [powerset_insert]
    rcases mem_union.mp t with l|r
    · exact mem_union_left _ (b.sub _ (left_sub V i A) l)
    · obtain ⟨U,hu,rfl⟩ := mem_image.mp r
      exact mem_union_right _ (mem_image_of_mem _ (b.sub _ (right_sub V i A) hu))
  · intro A sub
    unfold extend
    rw [card_union_of_disjoint (split_disjoint h (b.sub _ (left_sub V i A)) _),
        card_image_of_injOn (split_injective h (b.sub _ (right_sub V i A))),
        b.size _ (left_sub V i A), b.size _ (right_sub V i A),
        card_union_add_card_inter, slice_size h sub]
  · intro A B ab _ T t
    have m : lo V A ⊆ lo V B :=
      fun _ h' => mem_filter.mpr ⟨(mem_filter.mp h').1,ab (mem_filter.mp h').2⟩
    have n : hi V i A ⊆ hi V i B :=
      fun _ h' => mem_filter.mpr ⟨(mem_filter.mp h').1,ab (mem_filter.mp h').2⟩
    rcases mem_union.mp t with l|r
    · exact mem_union_left _ (b.mono _ _ (union_subset_union m n) (left_sub V i B) l)
    · obtain ⟨U,hu,rfl⟩ := mem_image.mp r
      exact mem_union_right _ (mem_image_of_mem _
        (b.mono _ _ (inter_subset_inter m n) (right_sub V i B) hu))
  · intro A _ T t R sub
    rcases mem_union.mp t with l|r
    · exact mem_union_left _ (b.down _ (left_sub V i A) T l R sub)
    · obtain ⟨U,hu,rfl⟩ := mem_image.mp r
      by_cases hr : i ∈ R
      · have le : R.erase i ⊆ U := by
          intro j hj
          exact (mem_insert.mp (sub (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
        exact mem_union_right _ (mem_image.mpr ⟨_,b.down _ (right_sub V i A) U hu _ le,
          insert_erase hr⟩)
      · have le : R ⊆ U := by
          intro j hj
          rcases mem_insert.mp (sub hj) with e|a
          · exact (hr (e ▸ hj)).elim
          · exact a
        exact mem_union_left _ (b.mono _ _ inter_subset_union (left_sub V i A)
          (b.down _ (right_sub V i A) U hu _ le))
  · intro A _ a supp zero
    exact extend_detects h D b a supp zero

theorem basis (V : Finset I) : ∃ D, Basis V D := by
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨id,fun _ h => h,fun _ _ => rfl,fun _ _ h _ => h,?_,?_⟩
    · intro A h T t R r
      have e : T = ∅ := by simpa using h t
      have g : R = ∅ := by simpa [e] using r
      simpa [g,e] using t
    · intro A _ a supp zero T t
      have e : T = ∅ := by simpa using t
      subst T
      by_cases z : ∅ ∈ A
      · simpa [upper] using zero ∅ z
      · exact supp ∅ t z
  | @insert i V h ih =>
    obtain ⟨D,b⟩ := ih
    exact ⟨_,extend_basis h D b⟩

def support (V : Finset I) (a : Coeff I) : Family I :=
  V.powerset.filter fun T => a T ≠ 0

def shadow (V : Finset I) (a : Coeff I) : Family I :=
  (support V a).biUnion Finset.powerset

/-- An upper-sum witness for each covered set, using one common basis. -/
theorem witness (V : Finset I) (a : Coeff I) (D : Family I → Family I)
    (b : Basis V D) {S : Finset I} (h : S ∈ shadow V a) :
    ∃ R ∈ D (support V a), S ∪ R ∈ support V (upper V a) := by
  obtain ⟨T,t,hs⟩ := mem_biUnion.mp h
  obtain ⟨ht,ne⟩ := mem_filter.mp t
  have sub : support V a ⊆ V.powerset := filter_subset _ _
  classical
  by_contra no
  let c : Coeff I := fun U => if S ⊆ U then a U else 0
  have hc (U : Finset I) (u : U ∈ V.powerset) (bad : U ∉ support V a) :
      c U = 0 := by
    have zero : a U = 0 := by
      by_contra e
      exact bad (mem_filter.mpr ⟨u,e⟩)
    simp [c,zero]
  have sums (R : Finset I) (r : R ∈ D (support V a)) : upper V c R = 0 := by
    have incl : S ∪ R ⊆ V :=
      union_subset ((mem_powerset.mp hs).trans (mem_powerset.mp ht))
        (mem_powerset.mp (b.sub _ sub r))
    have z : upper V a (S ∪ R) = 0 := by
      by_contra bad
      exact no ⟨R,r,mem_filter.mpr ⟨mem_powerset.mpr incl,bad⟩⟩
    rw [← z]
    unfold upper
    refine sum_congr rfl fun U _ => ?_
    have iff : S ∪ R ⊆ U ↔ S ⊆ U ∧ R ⊆ U :=
      ⟨fun e => ⟨subset_union_left.trans e,subset_union_right.trans e⟩,
       fun e => union_subset e.1 e.2⟩
    by_cases a0 : S ⊆ U <;> by_cases b0 : R ⊆ U <;> simp [c,a0,b0,iff]
  have z := b.detects (support V a) sub c hc sums T ht
  exact ne (by simpa [c,mem_powerset.mp hs] using z)

/-- The size of the entire downward closure is at most the product
of the two sparsities. No positivity on coefficients is required. -/
theorem sparsity (V : Finset I) (a : Coeff I) :
    (shadow V a).card ≤ (support V a).card * (support V (upper V a)).card := by
  obtain ⟨D,b⟩ := basis V
  let C := D (support V a) ×ˢ support V (upper V a)
  let erase : Finset I × Finset I → Finset I := fun z => z.2 \ z.1
  have sub : shadow V a ⊆ C.image erase := by
    intro S h
    obtain ⟨R,r,t⟩ := witness V a D b h
    have d := b.down _ (show support V a ⊆ V.powerset from filter_subset _ _) R r
      (R \ S) sdiff_subset
    refine mem_image.mpr ⟨(R \ S,S ∪ R),mem_product.mpr ⟨d,t⟩,?_⟩
    change (S ∪ R) \ (R \ S) = S
    ext i
    by_cases a0 : i ∈ S <;> by_cases b0 : i ∈ R <;> simp [a0,b0]
  calc
    _ ≤ (C.image erase).card := card_le_card sub
    _ ≤ C.card := card_image_le
    _ = _ := by
      unfold C
      rw [card_product,b.size _ (show support V a ⊆ V.powerset from filter_subset _ _)]

/-- Evaluate the multilinear polynomial at the indicator of S. -/
def evaluate (a : Coeff I) (S : Finset I) := ∑ T ∈ S.powerset, a T

def complement (V : Finset I) (a : Coeff I) : Coeff I :=
  fun S => (-1 : ℤ)^S.card * upper V a S

theorem at_complement (V : Finset I) (a : Coeff I) (S : Finset I) :
    evaluate (complement V a) S = evaluate a (V \ S) := by
  unfold evaluate complement upper
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  have filt : (V \ S).powerset = V.powerset.filter (fun T => T ∩ S = ∅) := by
    ext T
    simp only [mem_filter,mem_powerset]
    constructor
    · intro t
      refine ⟨t.trans sdiff_subset,eq_empty_iff_forall_not_mem.mpr ?_⟩
      intro i hi
      exact (mem_sdiff.mp (t (mem_inter.mp hi).1)).2 (mem_inter.mp hi).2
    · rintro ⟨tv,empty⟩ i hi
      refine mem_sdiff.mpr ⟨tv hi,fun hs => ?_⟩
      exact (eq_empty_iff_forall_not_mem.mp empty i) (mem_inter.mpr ⟨hi,hs⟩)
  rw [filt,sum_filter]
  refine sum_congr rfl fun T ht => ?_
  have pick : S.powerset.filter (fun R => R ⊆ T) = (T ∩ S).powerset := by
    ext R
    simp only [mem_filter,mem_powerset,subset_inter_iff,and_comm]
  calc
    _ = ∑ R ∈ S.powerset.filter (fun R => R ⊆ T), (-1 : ℤ)^R.card * a T := by
      rw [sum_filter]
      refine sum_congr rfl fun R _ => ?_
      split <;> simp
    _ = _ := by
      rw [pick,← Finset.sum_mul, sum_powerset_neg_one_pow_card]
      split <;> simp

theorem two_orientations (V : Finset I) (a : Coeff I) :
    (shadow V a).card ≤ (support V a).card * (support V (complement V a)).card := by
  have h : support V (complement V a) = support V (upper V a) := by
    ext T
    simp [support,complement]
  rw [h]
  exact sparsity V a

end CubeTree.Shadow
