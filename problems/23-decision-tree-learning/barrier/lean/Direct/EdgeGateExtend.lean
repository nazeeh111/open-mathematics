import Direct.EdgeGateMasks

/-! Every safe set of raw ones extends without changing the activated slots. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {E : Finset (Finset X)}
    {V R : Finset X} (touch : X → Finset Y) (base : Finset Y)

def activate (touch : X → Finset Y) (base : Finset Y) (R : Finset X) :=
  base ∪ R.biUnion touch

omit [DecidableEq X] in
theorem activate_mono {W : Finset X} (h : R ⊆ W) :
    activate touch base R ⊆ activate touch base W := by
  apply union_subset_union (Subset.refl _)
  exact biUnion_subset.mpr fun i hi j hj => mem_biUnion.mpr ⟨i,h hi,hj⟩

theorem extend_ones (dom : R ⊆ V) (live : ∀ e ∈ E, ¬ e ⊆ R) :
    ∃ p : Profile E V touch base, R ⊆ p.ones ∧ p.active = activate touch base R := by
  let U := activate touch base R
  let F := V.powerset.filter fun S =>
    R ⊆ S ∧ (∀ e ∈ E, ¬ e ⊆ S) ∧ activate touch base S ⊆ U
  have init : R ∈ F := mem_filter.mpr ⟨mem_powerset.mpr dom,Subset.refl _,live,Subset.refl _⟩
  obtain ⟨J,hJ,most⟩ := exists_max_image F card ⟨R,init⟩
  obtain ⟨d,a,b,c⟩ := mem_filter.mp hJ
  have eq : U = activate touch base J := Subset.antisymm (activate_mono touch base a) c
  refine ⟨⟨J,U,mem_powerset.mp d,b,eq,?_⟩,a,rfl⟩
  intro S j h z l
  have mem : S ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr h,a.trans j,z,union_subset
      (subset_union_left) (biUnion_subset.mpr l)⟩
  rw [eq_of_subset_of_card_le j (most S mem)]

theorem new_trigger {i : X} (fresh : ¬ touch i ⊆ activate touch base R) :
    (activate touch base R).card + 1 ≤ (activate touch base (insert i R)).card := by
  apply card_lt_card
  refine ⟨activate_mono touch base (subset_insert ..),fun no => fresh ?_⟩
  exact fun j hj => no (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_insert_self ..,hj⟩))

end Direct.GraphGate
