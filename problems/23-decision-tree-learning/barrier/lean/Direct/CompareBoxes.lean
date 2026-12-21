import Direct.CompareFiber

/-! Decode an edge from a leaf pair and a bit string with arbitrary entries on changing coordinates. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def swings (t : DT I) (j : I) (x : Input I) := univ.filter (changes t j x)

def flipSet (x : Input I) (U : Finset I) : Input I :=
    fun i => if i ∈ U then !(x i) else x i

theorem unmask {t : DT I} {j : I} {x y : Input I}
    {U V : Finset I} (hx : edge t j x) (hy : edge t j y) (h : samePair t j j x y)
    (a : U ⊆ swings t j x) (b : V ⊆ swings t j y)
    (e : flipSet x U = flipSet y V) : x = y ∧ U = V := by
  have xy : x = y := by
    funext i
    by_cases ui : i ∈ U
    · exact fiber_fixed hx hy h (mem_filter.mp (a ui)).2
    by_cases vi : i ∈ V
    · exact (fiber_fixed hy hx h.symm (mem_filter.mp (b vi)).2).symm
    simpa [flipSet,ui,vi] using congrFun e i
  subst y
  refine ⟨rfl,?_⟩
  ext i
  have v := congrFun e i
  by_cases ui : i ∈ U <;> by_cases vi : i ∈ V <;>
    cases xi : x i <;> simp [flipSet,xi,ui,vi] at v ⊢

def locations (t : DT I) (b : Bool) : Finset ℕ :=
  (univ.filter (fun x => t.run x = b)).image (fun x => addr x t)

theorem location {t : DT I} {x : Input I} {b : Bool} (h : t.run x = b) :
    addr x t ∈ locations t b :=
  mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem disjoint_labels (t : DT I) : Disjoint (locations t false) (locations t true) := by
  apply disjoint_left.mpr
  intro a u v
  obtain ⟨x,hx,px⟩ := mem_image.mp u
  obtain ⟨y,hy,py⟩ := mem_image.mp v
  have q := (addr_run (px.trans py.symm) (show between x y x from fun _ _ => rfl)).2
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at q
  contradiction

theorem location_bound (t : DT I) :
    (locations t false).card + (locations t true).card ≤ t.leaves := by
  have sub (b : Bool) : locations t b ⊆ range t.leaves := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (addr_lt _ _)
  rw [← card_union_of_disjoint (disjoint_labels t)]
  exact (card_le_card (union_subset (sub _) (sub _))).trans_eq (card_range _)

end Direct.Compare
