import Direct.Local

/-! Packing of short equality witnesses. A ball is computed in the
current set by counting positions with some short implication.
Implications may also run through positions that have been removed. -/

open Finset

namespace Direct.Geometry

variable {V P B : Type} (E : (V → Bit) → P → Bit)
    (allow : B → (V → Bit) → Prop)

/-- A block certifies the equality of the two encoded coordinates. -/
def Edge (i j : P) : Prop :=
  ∃ b, ∀ x, allow b x → E x i = E x j

def Close (t : ℕ) (i j : P) : Prop :=
  ∃ S : Finset B, S.card ≤ t ∧ ∀ x, Pass allow S x → E x i = E x j

theorem reverse {i j : P} (h : Edge E allow i j) : Edge E allow j i :=
  h.elim fun b hb => ⟨b,fun x hx => (hb x hx).symm⟩

theorem same (t : ℕ) (i : P) : Close E allow t i i :=
  ⟨∅,card_empty.le.trans (Nat.zero_le _),fun _ _ => rfl⟩

open scoped Classical
noncomputable def ball (U : Finset P) (i : P) (t : ℕ) :=
  U.filter fun j => Close E allow t j i

theorem step {i j k : P} {t : ℕ} (h : Edge E allow i j)
    (hc : Close E allow t j k) : Close E allow (t+1) i k := by
  classical
  obtain ⟨b,hb⟩ := h
  obtain ⟨S,hs,hx⟩ := hc
  refine ⟨insert b S, (card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
  intro x pass
  exact (hb x (pass b (mem_insert_self b S))).trans (hx x (pass.mono (subset_insert _ _)))

theorem in_ball {U : Finset P} {i j : P} {t : ℕ} :
    j ∈ ball E allow U i t ↔ j ∈ U ∧ Close E allow t j i := by
  exact mem_filter

theorem growth {U : Finset P} {i : P} (hi : i ∈ U) {a t : ℕ}
    (limit : U.card*a^t < (a+1)^t) :
    ∃ r < t, (ball E allow U i (r+1)).card*a ≤ (ball E allow U i r).card*(a+1) := by
  by_contra! fail
  have big : ∀ n ≤ t, (a+1)^n ≤ (ball E allow U i n).card * a^n := by
    intro n
    induction n
    · intro _
      rw [pow_zero, pow_zero, mul_one]
      exact card_pos.mpr ⟨i,(in_ball E allow).mpr ⟨hi,same E allow _ _⟩⟩
    rename_i n ih
    intro hn
    have prod := Nat.mul_le_mul_right (a+1) (ih (by omega))
    have gain := Nat.mul_le_mul_right (a^n) (fail n hn).le
    rw [pow_succ, pow_succ]
    exact prod.trans (by simpa only [mul_comm, mul_assoc, mul_left_comm] using gain)
  apply (not_le.mpr limit)
  refine (big t le_rfl).trans (Nat.mul_le_mul_right _ ?_)
  exact card_le_card (filter_subset _ U)

variable [DecidableEq P]

/-- Distinct cores neither intersect nor have a linking edge. -/
def Separated (F : Finset (Finset P)) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, ∀ i ∈ S, ∀ j ∈ T, (i = j ∨ Edge E allow i j) → S = T

omit [DecidableEq P] in
theorem disjoint {F : Finset (Finset P)} (sep : Separated E allow F) :
    (F : Set (Finset P)).PairwiseDisjoint id := by
  intro S hs T ht ne
  apply disjoint_left.mpr
  intro i hi hi'
  exact ne (sep S hs T ht i hi i hi' (Or.inl rfl))

omit [DecidableEq P] in
theorem near {U : Finset P} {c i j : P} {t : ℕ}
    (hi : i ∈ ball E allow U c t) (hj : j ∈ U)
    (h : i = j ∨ Edge E allow i j) : j ∈ ball E allow U c (t+1) := by
  refine (in_ball E allow).mpr ⟨hj,?_⟩
  have close := ((in_ball E allow).mp hi).2
  rcases h with rfl | h
  · obtain ⟨S,hs,hx⟩ := close
    exact ⟨S,hs.trans (Nat.le_succ t),hx⟩
  exact step E allow (reverse E allow h) close

theorem separate_insert {U A : Finset P} {F : Finset (Finset P)}
    (separate : Separated E allow F)
    (inside : ∀ S ∈ F, S ⊆ U)
    (away : ∀ i ∈ A, ∀ j ∈ U, ¬(i = j ∨ Edge E allow i j)) :
    Separated E allow (insert A F) := by
  intro S hs₀ T ht₀ i hi j hj h
  rcases mem_insert.mp hs₀ with rfl | hs
  · rcases mem_insert.mp ht₀ with rfl | ht
    · rfl
    exact (away i hi j (inside T ht hj) h).elim
  rcases mem_insert.mp ht₀ with rfl | ht
  · apply (away j hj i (inside S hs hi) _).elim
    exact h.imp Eq.symm (reverse E allow)
  exact separate S hs T ht i hi j hj h

/-- Remove one ball and its next layer at a time. The retained
mass and all short implication witnesses are simultaneous. -/
theorem pack (U : Finset P) {a t : ℕ}
    (limit : U.card * a^t < (a+1)^t) :
    ∃ F : Finset (Finset P), Separated E allow F ∧
      (∀ S ∈ F, S ⊆ U ∧ ∃ c ∈ S, ∀ i ∈ S, Close E allow t i c) ∧
      U.card*a ≤ (F.biUnion id).card*(a+1) := by
  induction U using Finset.strongInductionOn
  rename_i U ih
  obtain hu | ⟨c,hc⟩ := U.eq_empty_or_nonempty
  · exact ⟨∅, by simp [Separated], by simp, by simp [hu]⟩
  obtain ⟨r,hr,size⟩ := growth E allow hc limit
  let A := ball E allow U c r
  let D := ball E allow U c (r+1)
  let W := U \ D
  have da : D ⊆ U := filter_subset _ _
  have cc : c ∈ A := (in_ball E allow).mpr ⟨hc,same E allow r c⟩
  have cd : c ∈ D := (in_ball E allow).mpr ⟨hc,same E allow _ _⟩
  have sub : W ⊂ U := (ssubset_iff_of_subset sdiff_subset).mpr ⟨c,hc,fun h => (mem_sdiff.mp h).2 cd⟩
  obtain ⟨F,sep,good,mass⟩ := ih W sub (lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card sub.1)) limit)
  have inc : ∀ S ∈ F, S ⊆ W := fun S hs => (good S hs).1
  have away : ∀ i ∈ A, ∀ j ∈ W, ¬ (i = j ∨ Edge E allow i j) := by
    intro i hi j hj edge
    obtain ⟨ju,jd⟩ := mem_sdiff.mp hj
    exact jd (near E allow hi ju edge)
  refine ⟨insert A F, separate_insert E allow sep inc away, ?_, ?_⟩
  · intro S hs
    rcases mem_insert.mp hs with eq | mem
    · subst S
      refine ⟨filter_subset _ _,c,cc,?_⟩
      intro i hi
      obtain ⟨Z,small,imp⟩ := ((in_ball E allow).mp hi).2
      exact ⟨Z,small.trans hr.le,imp⟩
    exact ⟨(inc S mem).trans sub.1, (good S mem).2⟩
  have disj : Disjoint A (F.biUnion id) := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨S,hS,mem⟩ := mem_biUnion.mp h
    exact away i hi i (inc S hS mem) (Or.inl rfl)
  rw [biUnion_insert, id_eq, card_union_of_disjoint disj, add_mul, add_comm (A.card * (a+1))]
  rw [← card_sdiff_add_card_eq_card da, add_mul]
  exact Nat.add_le_add mass size

end Direct.Geometry
