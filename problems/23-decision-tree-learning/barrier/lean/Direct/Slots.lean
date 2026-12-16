import Barrier.Cube

/-! Unambiguous signed terms and routing. A capacity bound protects
a surviving owner's entire half-subset, including its routing index.
The rating and the moment argument for finding short permutations
appear in the paper. This file works for every choice of permutations. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slots

variable {m : ℕ} {Owner : Type}
abbrev Side (m : ℕ) := Fin (m+m)
abbrev Pos (m : ℕ) := Side m × Side m
abbrev Rank (m : ℕ) := Side m → Side m → Side m ≃ Side m

structure Term (m : ℕ) where
  bucket : Side m
  half : Finset (Side m)
  size : half.card = m
  inhabited : half.Nonempty

def first (a : Term m) : Pos m := (a.bucket,a.half.min' a.inhabited)

def positive (a : Term m) : Finset (Pos m) :=
  a.half.image (fun i => (a.bucket,i))

theorem pos_iff {a : Term m} {b i : Side m} :
    (b,i) ∈ positive a ↔ a.bucket = b ∧ i ∈ a.half := by
  simp [positive,and_comm]

theorem route_in (a : Term m) : first a ∈ positive a :=
  pos_iff.mpr ⟨rfl,min'_mem _ _⟩

def satisfied (r : Rank m) (a : Term m) (X : Pos m → Bool) : Prop :=
  (∀ i, X (a.bucket,i) = true ↔ i ∈ a.half) ∧
  (∀ j, j ≠ a.bucket → ∀ i, (∀ v ∈ a.half, r j a.bucket i ≤ r a.bucket j v) →
    X (j,i) = false)

theorem pure (r : Rank m) (a : Term m) :
    satisfied r a (fun p => decide (p ∈ positive a)) := by
  constructor
  · intro i
    simp [pos_iff]
  · intro j ne i _
    simp [pos_iff,Ne.symm ne]

theorem conflict {r : Rank m} {a b : Term m} {X : Pos m → Bool}
    (ha : satisfied r a X) (hb : satisfied r b X) : a = b := by
  by_cases same : a.bucket = b.bucket
  · have sets : a.half = b.half := by
      ext i
      rw [←ha.1,←hb.1,same]
    cases a
    cases b
    simp_all
  obtain ⟨i,hi,hmin⟩ := exists_min_image a.half (r a.bucket b.bucket) a.inhabited
  obtain ⟨j,hj,jmin⟩ := exists_min_image b.half (r b.bucket a.bucket) b.inhabited
  rcases le_total (r a.bucket b.bucket i) (r b.bucket a.bucket j) with h|h
  · have e := hb.2 _ same i (fun k hk => h.trans (jmin k hk))
    exact False.elim ((show true ≠ false by decide) (((ha.1 _).mpr hi).symm.trans e))
  · have e := ha.2 _ (Ne.symm same) j (fun k hk => h.trans (hmin k hk))
    exact False.elim ((show true ≠ false by decide) (((hb.1 _).mpr hj).symm.trans e))

def passes (r : Rank m) (X : Pos m → Bool)
    (label : Pos m → Option Owner) (word : Owner → Option (Term m)) (u : Owner) : Prop :=
  ∃ a, word u = some a ∧ satisfied r a X ∧ label (first a) = some u

theorem unambiguous {r : Rank m} {X : Pos m → Bool} {label : Pos m → Option Owner}
    {word : Owner → Option (Term m)} {u v : Owner}
    (left : passes r X label word u) (right : passes r X label word v) : u = v := by
  obtain ⟨a,_,pa,la⟩ := left
  obtain ⟨b,_,pb,lb⟩ := right
  obtain rfl := conflict pa pb
  exact Option.some.inj (la.symm.trans lb)

/-- A subthreshold touched set still leaves a whole half-subset
free. This includes all routing bits at the first positive position. -/
theorem room (pos : 0 < m) (D : Finset (Pos m)) (sparse : D.card < (m+m)*m) :
    ∃ a : Term m, Disjoint (positive a) D := by
  let hit := fun i : Side m => univ.filter fun j : Side m => (i,j) ∈ D
  have eq : ∑ i, (hit i).card = D.card := by
    have sum : (univ.filter (fun p : Pos m => p ∈ D)).card = D.card := by simp
    rw [card_filter,Fintype.sum_prod_type] at sum
    simpa only [hit, card_filter] using sum
  have some : ∃ i, (hit i).card < m := by
    by_contra! h
    have low := sum_le_sum (s := univ) (fun i _ => h i)
    rw [eq] at low
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at low
    omega
  obtain ⟨i,hi⟩ := some
  have cap : m ≤ (univ \ hit i).card := by
    rw [card_sdiff (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq cap
  let a : Term m := ⟨i,T,size,card_pos.mp (size.symm ▸ pos)⟩
  refine ⟨a, disjoint_left.mpr ?_⟩
  rintro ⟨b,j⟩ h hd
  obtain ⟨e,hj⟩ := pos_iff.mp h
  subst b
  exact (mem_sdiff.mp (sub hj)).2 (mem_filter.mpr ⟨mem_univ _,hd⟩)

theorem propose (r : Rank m) (pos : 0 < m)
    (D : Finset (Pos m)) (sparse : D.card < (m+m)*m) (owner : Owner)
    (label : Pos m → Option Owner) (word : Owner → Option (Term m)) :
    ∃ (X : Pos m → Bool) (label' : Pos m → Option Owner)
      (word' : Owner → Option (Term m)),
      (∀ j ∈ D, X j = false ∧ label' j = label j) ∧
      (∀ u ≠ owner, word' u = word u) ∧ passes r X label' word' owner := by
  obtain ⟨a,clear⟩ := room pos D sparse
  refine ⟨fun p => decide (p ∈ positive a),
    fun j => if j = first a then some owner else label j,
    fun u => if u = owner then some a else word u,?_,?_,?_⟩
  · intro j hj
    have miss : j ∉ positive a := fun h => disjoint_left.mp clear h hj
    have ne : j ≠ first a := fun h => miss (h.symm ▸ route_in a)
    simp [ne,miss]
  · intro u ne
    simp [ne]
  exact ⟨a,by simp,pure r a,by simp⟩

end Direct.Slots
