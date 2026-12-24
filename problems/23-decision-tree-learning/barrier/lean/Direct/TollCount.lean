import Direct.TollExpose

/-! Trace every maximal zero through a split according to its tested coordinate. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fb I}
    {i : I} {A : Finset I}

def zeros (f : Fb I) : Finset (Finset I) := univ.filter (negative f)

theorem mem_zeros : A ∈ zeros f ↔ negative f A := by simp [zeros]

omit [Fintype I] in
theorem negative_left (a : negative f A) (c : i ∈ A) :
    negative (atBit f i false) (A.erase i) := by
  have eq : Crown.pin (bans (A.erase i)) i false = bans A := by
    funext j
    by_cases same : j = i <;> simp [bans,Crown.pin,same,c]
  refine ⟨by rw [atBit,eq,a.1],?_⟩
  intro j hj
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  rw [atBit,pin_commute _ _ _ ne,eq]
  exact a.2 j mem

omit [Fintype I] in
theorem negative_right (a : negative f A) (c : i ∉ A) :
    negative (atBit f i true) A := by
  have eq : Crown.pin (bans A) i true = bans A := by
    simpa [bans,c] using (pin_self (bans A) i)
  refine ⟨by rw [atBit,eq,a.1],?_⟩
  intro j hj
  have ne : j ≠ i := by rintro rfl; exact c hj
  rw [atBit,pin_commute _ _ _ ne,eq]
  exact a.2 j hj

theorem zeros_query (f : Fb I) (i : I) :
    (zeros f).card ≤ (zeros (atBit f i false)).card + (zeros (atBit f i true)).card := by
  let u := zeros (atBit f i false)
  let w := zeros (atBit f i true)
  have sub : zeros f ⊆ u.image (insert i) ∪ w := by
    intro C h
    by_cases a : i ∈ C
    · have z := negative_left (mem_zeros.mp h) a
      exact mem_union_left _ (mem_image.mpr ⟨C.erase i,mem_zeros.mpr z,insert_erase a⟩)
    exact mem_union_right _ (mem_zeros.mpr (negative_right (mem_zeros.mp h) a))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))

theorem zeros_none : (zeros (Crown.flat true : Fb I)).card = 0 := by
  apply card_eq_zero.mpr
  ext A
  simp
  intro h
  have v := (mem_zeros.mp h).1
  contradiction

theorem zeros_all : (zeros (Crown.flat false : Fb I)).card ≤ 1 := by
  have sub : zeros (Crown.flat false : Fb I) ⊆ {∅} := by
    intro C h
    apply mem_singleton.mpr
    ext j
    simp
    intro hj
    have v := (mem_zeros.mp h).2 j hj
    contradiction
  exact (card_le_card sub).trans (by simp)

end Direct.Toll
