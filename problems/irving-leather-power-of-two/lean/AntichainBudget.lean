import IntervalBudget
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-!
# Antichains of rank thresholds from complete strict profiles

Order the nontrivial threshold sets by inclusion. Minimal members of
the code reconstruct an assignment. The common link of an antichain
is itself convex on the lines and avoids all the men of the antichain.
The incidence estimate specializes to an upper bound of ten on four
couples without a rotation representation.
-/

namespace IrvingLeather.RankHistory
open StableMarriage Finset
noncomputable section
open scoped Classical

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {n : ℕ}
abbrev Labels (n : ℕ) := Finset (Family n)

def separated (A : Labels n) : Prop :=
  ∀ C ∈ A, ∀ D ∈ A, C ⊆ D → C = D

def collections (X : Labels n) := X.powerset.filter separated

def level (X : Labels n) (k : ℕ) := (collections X).filter (fun A => A.card = k)

def core (p : Profile n) (μ : Matching n) :=
  (code p μ).filter fun C => ∀ D ∈ code p μ, D ⊆ C → C = D

lemma sub_separated {A T : Labels n} (h : separated A) (sub : T ⊆ A) :
    separated T :=
  fun C hc D hd => h C (sub hc) D (sub hd)

lemma col_iff {A X : Labels n} :
    A ∈ collections X ↔ A ⊆ X ∧ separated A := by
  simp only [collections, mem_filter, mem_powerset]

lemma level_iff {A X : Labels n} {k : ℕ} :
    A ∈ level X k ↔ (A ⊆ X ∧ separated A) ∧ A.card = k := by
  simp only [level, mem_filter, col_iff]

variable (p : Profile n)

theorem core_mem (μ : Matching n) : core p μ ∈ collections (events p) := by
  refine col_iff.mpr ⟨fun _ h => (mem_filter.mp (mem_filter.mp h).1).1, ?_⟩
  intro C hc D hd sub
  exact ((mem_filter.mp hd).2 C (mem_filter.mp hc).1 sub).symm

theorem recover (μ : Matching n) (C : Family n) :
    C ∈ code p μ ↔ C ∈ events p ∧ ∃ D ∈ core p μ, D ⊆ C := by
  constructor
  · intro hc
    let s := (code p μ).filter fun D => D ⊆ C
    obtain ⟨D,hd,hmin⟩ := exists_min_image s card
      ⟨C,mem_filter.mpr ⟨hc,Subset.rfl⟩⟩
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    refine ⟨(mem_filter.mp hc).1,D,mem_filter.mpr ⟨h1,?_⟩,h2⟩
    intro E he sub
    exact (eq_of_subset_of_card_le sub (hmin E
      (mem_filter.mpr ⟨he,Subset.trans sub h2⟩))).symm
  · rintro ⟨he,D,hd,sub⟩
    exact mem_filter.mpr ⟨he,sub (mem_filter.mp (mem_filter.mp hd).1).2⟩

theorem core_inj : Set.InjOn (core p) (stable p : Set (Matching n)) := by
  intro μ hm ν hn eq
  apply injective_code p hm hn
  ext C
  rw [recover p μ, recover p ν, eq]

theorem count_collections :
    numStableMatchings p ≤ (collections (events p)).card := by
  have eq : numStableMatchings p = (stable p).card := by
    simp [numStableMatchings, stable, Fintype.card_subtype]
  rw [eq]
  exact card_le_card_of_injOn (core p) (fun μ _ => core_mem p μ) (core_inj p)

def linkOf (X A : Labels n) :=
  X.filter fun C => ∀ D ∈ A, ¬ C ⊆ D ∧ ¬ D ⊆ C

lemma distinct_lines {C D : Family n} (h₁ : ¬ C ⊆ D) (h₂ : ¬ D ⊆ C) :
    Disjoint (actors p C) (actors p D) := by
  rw [disjoint_left]
  intro i hi hj
  exact (comparable (stable p) (row p i) (mem_filter.mp hi).2
    (mem_filter.mp hj).2).elim h₁ h₂

lemma many_lines {A : Labels n} (sub : A ⊆ events p) (sep : separated A) :
    2*A.card ≤ (touched p A).card := by
  unfold touched
  rw [card_biUnion]
  · have lb : (∑ _C ∈ A, 2) ≤ ∑ C ∈ A, (actors p C).card :=
      sum_le_sum (fun _ h => event_size p (sub h))
    simpa [Nat.mul_comm] using lb
  · intro C hc D hd hne
    exact distinct_lines p (fun h => hne (sep C hc D hd h))
      (fun h => hne (sep D hd C hc h).symm)

lemma width_bound {A X : Labels n} (sub : X ⊆ events p) (mem : A ∈ collections X) :
    2*A.card ≤ (touched p X).card := by
  obtain ⟨hA,h⟩ := col_iff.mp mem
  apply (many_lines p (Subset.trans hA sub) h).trans
  apply card_le_card
  intro i hi
  obtain ⟨C,hc,ha⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨C,hA hc,ha⟩

lemma link_convex (X A : Labels n) (cv : lineConvex p X) :
    lineConvex p (linkOf X A) := by
  intro i C D E hc he hd ed dc
  obtain ⟨hc',ic⟩ := mem_filter.mp hc
  obtain ⟨he',ie⟩ := mem_filter.mp he
  obtain ⟨cx,hC⟩ := mem_filter.mp hc'
  obtain ⟨ex,hE⟩ := mem_filter.mp he'
  have dx := cv i C D E (mem_filter.mpr ⟨cx,ic⟩) (mem_filter.mpr ⟨ex,ie⟩) hd ed dc
  refine mem_filter.mpr ⟨dx,?_⟩
  intro B hb
  exact ⟨fun db => (hE B hb).1 (Subset.trans ed db),
    fun bd => (hC B hb).2 (Subset.trans bd dc)⟩

lemma link_lines {X A : Labels n} (sub : X ⊆ events p)
    (hA : A ∈ collections X) :
    (touched p (linkOf X A)).card + 2*A.card ≤ (touched p X).card := by
  obtain ⟨ax,sep⟩ := col_iff.mp hA
  have dis : Disjoint (touched p (linkOf X A)) (touched p A) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨C,hc,ic⟩ := mem_biUnion.mp hi
    obtain ⟨D,hd,id⟩ := mem_biUnion.mp hj
    obtain ⟨a,b⟩ := (mem_filter.mp hc).2 D hd
    exact disjoint_left.mp (distinct_lines p a b) ic id
  have rel : touched p (linkOf X A) ∪ touched p A ⊆ touched p X := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨C,hc,hit⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨C,(mem_filter.mp hc).1,hit⟩
    · obtain ⟨C,hc,hit⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨C,ax hc,hit⟩
  have z := card_le_card rel
  rw [card_union_of_disjoint dis] at z
  exact (Nat.add_le_add_left (many_lines p (Subset.trans ax sub) sep) _).trans z

theorem link_budget {X A : Labels n} (sub : X ⊆ events p)
    (cv : lineConvex p X) (hA : A ∈ collections X)
    {s : ℕ} (size : (touched p X).card ≤ s) :
    2*(linkOf X A).card ≤ (s-2*A.card)*(s-2*A.card-1) := by
  have lb := link_lines p sub hA
  have up : (touched p (linkOf X A)).card ≤ s-2*A.card := by omega
  have lsub : linkOf X A ⊆ events p := Subset.trans (filter_subset _ _) sub
  exact (interval_size p _ lsub (link_convex p X A cv)).trans
    (Nat.mul_le_mul up (Nat.sub_le_sub_right up 1))

lemma next_count (X A : Labels n) (k : ℕ) (ha : A ∈ level X k) :
    ((level X (k+1)).filter fun D => A ⊆ D).card ≤ (linkOf X A).card := by
  let extend := fun C : Family n => insert C A
  have sub : ((level X (k+1)).filter fun D => A ⊆ D) ⊆ (linkOf X A).image extend := by
    intro D hd
    obtain ⟨hy,ad⟩ := mem_filter.mp hd
    obtain ⟨⟨dx,h⟩,size⟩ := level_iff.mp hy
    have d : (D \ A).card = 1 := by
      have e := card_sdiff_add_card_inter D A
      rw [inter_eq_right.mpr ad] at e
      have ah := (level_iff.mp ha).2
      omega
    obtain ⟨C,hc⟩ := card_eq_one.mp d
    have only (E : Family n) : E ∈ D \ A ↔ E = C := by rw [hc,mem_singleton]
    obtain ⟨cd,ca⟩ := mem_sdiff.mp ((only C).mpr rfl)
    refine mem_image.mpr ⟨C,mem_filter.mpr ⟨dx cd,?_⟩,?_⟩
    · intro E he
      exact ⟨fun ce => ca ((h C cd E (ad he) ce).symm ▸ he),
        fun ec => ca (h E (ad he) C cd ec ▸ he)⟩
    · ext E
      simp only [extend,mem_insert]
      constructor
      · rintro (rfl|hE)
        · exact cd
        · exact ad hE
      · intro hE
        by_cases e : E ∈ A
        · exact Or.inr e
        · exact Or.inl ((only E).mp (mem_sdiff.mpr ⟨hE,e⟩))
  exact (card_le_card sub).trans card_image_le

theorem incidence {X : Labels n} (sub : X ⊆ events p)
    (cv : lineConvex p X) {s : ℕ} (size : (touched p X).card ≤ s) (k : ℕ) :
    (k+1)*(level X (k+1)).card ≤
      (level X k).card * (((s-2*k)*(s-2*k-1))/2) := by
  let B := level X (k+1)
  let A := level X k
  have down (D : Labels n) (hd : D ∈ B) :
      ((A.filter fun C => C ⊆ D).card) = k+1 := by
    obtain ⟨⟨dx,sep⟩,cardD⟩ := level_iff.mp hd
    have eq : (A.filter fun C => C ⊆ D) = D.powersetCard k := by
      ext C
      simp only [A,mem_filter,level_iff,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h =>
        ⟨⟨⟨Subset.trans h.1 dx,sub_separated sep h.1⟩,h.2⟩,h.1⟩⟩
    rw [eq,card_powersetCard,cardD,Nat.choose_succ_self_right]
  have up (C : Labels n) (hc : C ∈ A) :
      ((B.filter fun D => C ⊆ D).card) ≤ (s-2*k)*(s-2*k-1)/2 := by
    have h := level_iff.mp hc
    have e := link_budget p sub cv (col_iff.mpr h.1) size
    rw [h.2] at e
    have u := next_count X C k hc
    change ((level X (k+1)).filter fun D => C ⊆ D).card ≤ _
    omega
  calc
    (k+1)*(level X (k+1)).card = ∑ _D ∈ B, (k+1) := by simp [B,Nat.mul_comm]
    _ = ∑ D ∈ B, ∑ C ∈ A, if C ⊆ D then 1 else 0 := by
      refine sum_congr rfl fun D h => ?_
      simp only [← card_filter,down D h]
    _ = ∑ C ∈ A, ∑ D ∈ B, if C ⊆ D then 1 else 0 := sum_comm
    _ ≤ ∑ _C ∈ A, (s-2*k)*(s-2*k-1)/2 := by
      refine sum_le_sum fun C h => ?_
      simpa only [← card_filter] using up C h
    _ = _ := by simp [A]

theorem split_levels {X : Labels n} (sub : X ⊆ events p) (d : ℕ)
    (size : (touched p X).card ≤ 2*d+1) :
    (collections X).card = ∑ k ∈ range (d+1), (level X k).card := by
  calc
    (collections X).card = ∑ A ∈ collections X, ∑ k ∈ range (d+1),
        if A.card = k then 1 else 0 := by
      trans ∑ _A ∈ collections X, 1
      · simp
      refine sum_congr rfl fun A hA => ?_
      have := width_bound p sub hA
      have le : A.card < d+1 := by omega
      simp [le]
    _ = ∑ k ∈ range (d+1), ∑ A ∈ collections X, if A.card = k then 1 else 0 := sum_comm
    _ = _ := by simp only [level,card_filter]

theorem zero_level (X : Labels n) : (level X 0).card ≤ 1 := by
  have h : level X 0 ⊆ {∅} := by
    intro A ha
    exact mem_singleton.mpr (card_eq_zero.mp (level_iff.mp ha).2)
  exact (card_le_card h).trans_eq (card_singleton _)

theorem four_interval {X : Labels n} (sub : X ⊆ events p) (cv : lineConvex p X)
    (size : (touched p X).card ≤ 4) : (collections X).card ≤ 10 := by
  have eq := split_levels p sub 2 (by omega)
  have h := zero_level X
  have a := incidence p sub cv size 0
  have b := incidence p sub cv size 1
  norm_num [sum_range_succ] at eq a b
  omega

theorem all_convex : lineConvex p (events p) := fun i _ _ _ _ _ h _ _ =>
  (event_exists p _).mpr ⟨i,h⟩

theorem four_upper (q : Profile 4) : numStableMatchings q ≤ 10 := by
  have size : (touched q (events q)).card ≤ 4 := by
    simpa using card_le_univ (touched q (events q))
  exact (count_collections q).trans (four_interval q Subset.rfl (all_convex q) size)

theorem case_two : IrvingLeather.maxStableMatchings (2^2) = IrvingLeather.irvingLeatherCount 2 := by
  refine Nat.le_antisymm ?_ IrvingLeather.SmallCases.four_lower
  change IrvingLeather.maxStableMatchings 4 ≤ 10
  unfold IrvingLeather.maxStableMatchings
  exact Finset.sup_le (fun q _ => four_upper q)

#print axioms count_collections
#print axioms link_budget
#print axioms incidence
#print axioms split_levels
#print axioms case_two

end
end IrvingLeather.RankHistory
