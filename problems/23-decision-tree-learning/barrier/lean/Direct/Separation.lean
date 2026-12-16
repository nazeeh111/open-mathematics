import Direct.Bins
import Direct.Geometry
import Direct.Transfer

/-! If a family's small separated cores have low total mass, large
cores certify the block paths used in decoding. -/

open Finset
namespace Direct.Geometry

variable {V P B : Type} [Fintype P] [DecidableEq P]
    (E : (V → Bit) → P → Bit) (allow : B → (V → Bit) → Prop)

def SmallMass (a j : ℕ) : Prop :=
  ∀ F : Finset (Finset P), Separated E allow F →
    (∀ S ∈ F, j*S.card ≤ Fintype.card P) →
    (F.biUnion id).card*a ≤ Fintype.card P

theorem sparse_large {j : ℕ} (F : Finset (Finset P))
    (sep : Separated E allow F) (big : ∀ S ∈ F, Fintype.card P < j*S.card) :
    F.card ≤ j := by
  by_cases ne : F.Nonempty
  · have h := card_le_univ (F.biUnion id)
    rw [card_biUnion (disjoint E allow sep)] at h
    have strict := sum_lt_sum_of_nonempty ne big
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum] at strict
    have large : F.card * Fintype.card P < j * Fintype.card P := lt_of_lt_of_le strict (Nat.mul_le_mul_left _ h)
    exact (Nat.lt_of_mul_lt_mul_right large).le
  simp [not_nonempty_iff_eq_empty.mp ne]

/-- Keep large cores and bound the erased complement directly.
The parameter a is the reciprocal mass allowance per loss. -/
theorem retained {a j t : ℕ} (hm : SmallMass E allow a j)
    (limit : Fintype.card P * a^t < (a+1)^t) :
    ∃ F : Finset (Finset P), F.card ≤ j ∧
      (∀ S ∈ F, ∃ c ∈ S, ∀ i ∈ S, Close E allow t i c) ∧
      (univ \ F.biUnion id).card*a ≤ 2*Fintype.card P := by
  obtain ⟨F,sep,good,mass⟩ := pack E allow univ (a := a) (t := t) (by simpa using limit)
  let low := F.filter fun S => j * S.card ≤ Fintype.card P
  let big := F.filter fun S => Fintype.card P < j * S.card
  have hs : low ⊆ F := filter_subset _ _
  have hb : big ⊆ F := filter_subset _ _
  have sepLow : Separated E allow low := fun s u t v => sep s (hs u) t (hs v)
  have sepBig : Separated E allow big := fun s u t v => sep s (hb u) t (hb v)
  have submass := hm low sepLow (fun s h => (mem_filter.mp h).2)
  have few := sparse_large E allow (j := j) big sepBig (fun s h => (mem_filter.mp h).2)
  refine ⟨big,few,fun S h => (good S (hb h)).2,?_⟩
  have joined : F.biUnion id ⊆ low.biUnion id ∪ big.biUnion id := by
    intro i hi
    obtain ⟨S,hS,mem⟩ := mem_biUnion.mp hi
    rcases le_or_gt (j*S.card) (Fintype.card P) with h | h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hS,h⟩,mem⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hS,h⟩,mem⟩)
  have cmp := Nat.mul_le_mul_right a ((card_le_card joined).trans (card_union_le _ _))
  have maxcard := card_le_univ (F.biUnion id)
  have exactSize := congrArg (fun n => n*a) (card_sdiff_add_card_eq_card (subset_univ (big.biUnion id)))
  simp only [card_univ] at mass exactSize
  linarith only [mass, cmp, maxcard, submass, exactSize]

theorem centers [Nonempty P] {a j t : ℕ} (hj : 0 < j)
    (hm : SmallMass E allow a j)
    (limit : Fintype.card P * a^t < (a+1)^t) :
    ∃ (D : Finset P) (center : Fin j → P) (rep : P → Fin j),
      D.card*a ≤ 2*Fintype.card P ∧
      ∀ i ∉ D, Close E allow t i (center (rep i)) := by
  classical
  obtain ⟨F,few,inCore,erased⟩ := retained E allow hm limit
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card F ≤ Fintype.card (Fin j) by simpa using few)
  have support : ∀ S : F, ∃ c : P, ∀ i ∈ S.val, Close E allow t i c := fun S =>
    (inCore S.val S.property).imp (fun _ h => h.2)
  choose ctr link using support
  let p := Classical.arbitrary P
  let center : Fin j → P := fun i => if h : ∃ S : F, idx S = i then ctr (Classical.choose h) else p
  have inv : ∀ S : F, center (idx S) = ctr S := by
    intro S
    have h : ∃ T : F, idx T = idx S := ⟨S,rfl⟩
    have eq : Classical.choose h = S := idx.injective (Classical.choose_spec h)
    simp only [center, dif_pos h, eq]
  let D := univ \ F.biUnion id
  have index : ∀ i : P, ∃ k : Fin j, i ∉ D → Close E allow t i (center k) := by
    intro i
    by_cases di : i ∈ D
    · exact ⟨⟨0,hj⟩,fun ni => (ni di).elim⟩
    have mem : i ∈ F.biUnion id := Classical.byContradiction fun hn => di (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    obtain ⟨S,hs,hi⟩ := mem_biUnion.mp mem
    refine ⟨idx ⟨S,hs⟩,fun _ => ?_⟩
    rw [inv]
    exact link ⟨S,hs⟩ i hi
  choose rep good using index
  exact ⟨D,center,rep,erased,good⟩

end Direct.Geometry

namespace Direct.Scheme

open Geometry

variable {V P B L A I : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    (G : Scheme V P B L A I)

theorem paths_of_small_mass {a j t K e : ℕ} (hj : 0 < j)
    (limit : Fintype.card P * a^t < (a+1)^t)
    (margin : 2*Fintype.card P < (e+1)*a)
    (h : ∀ M : Finset (Row B L A), M.card ≤ K → SmallMass G.code (G.allows M) a j) :
    G.Links K e t j := by
  intro M cost
  obtain ⟨D,center,rep,size,paths⟩ := centers G.code (G.allows M) hj (h M cost) limit
  refine ⟨D,center,rep,?_,paths⟩
  have less := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt size margin)
  exact Nat.le_of_lt_succ less

end Direct.Scheme
