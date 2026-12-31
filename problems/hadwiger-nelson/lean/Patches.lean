import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
A common ultrafilter of small translations completes a dense open
colouring at every point. Disjointness of the initial open sets is
needed only for uniqueness on their union. These lemmas work in any
normed additive commutative group.
-/

open Set Filter Topology
namespace PlaneSix.Patches
variable {E : Type*} [NormedAddCommGroup E] {ι : Type*}

def Avoids (V : Set E) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, dist x y ≠ 1

lemma translates (x y h : E) : dist (x+h) (y+h) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]

theorem open_closed_exclusion {V : Set E} (op : IsOpen V) (good : Avoids V)
    {x y : E} (hx : x ∈ V) (hy : y ∈ closure V) : dist x y ≠ 1 := by
  let N := {z : E | x + (z-y) ∈ V}
  have on : IsOpen N :=
    op.preimage (continuous_const.add (continuous_id.sub continuous_const))
  have yn : y ∈ N := by simpa [N] using hx
  obtain ⟨z,hz,hv⟩ := mem_closure_iff.mp hy N on yn
  have d : dist (x+(z-y)) z ≠ 1 := good _ hz _ hv
  have eq := translates x y (z-y)
  rw [add_sub_cancel] at eq
  exact eq ▸ d

theorem straddle {V K : Set E} (op : IsOpen V) (good : Avoids V)
    (conn : IsPreconnected K) (sub : K ⊆ closure V)
    {u v p : E} (hu : u ∈ K) (hv : v ∈ K)
    (close : dist p u < 1) (far : 1 < dist p v) : p ∉ closure V := by
  intro hp
  let N := {z : E | dist z u < 1} ∩ {z : E | 1 < dist z v}
  have on : IsOpen N := (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
    (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  obtain ⟨z,⟨h1,h2⟩,hz⟩ := mem_closure_iff.mp hp N on ⟨close,far⟩
  have f : Continuous (fun q : E => dist z q) := continuous_const.dist continuous_id
  obtain ⟨q,hq,eq⟩ := conn.intermediate_value hu hv f.continuousOn
    (show (1:ℝ) ∈ Icc (dist z u) (dist z v) from ⟨le_of_lt h1,le_of_lt h2⟩)
  exact open_closed_exclusion op good hz (sub hq) eq

theorem bounded_component {V K : Set E} (op : IsOpen V) (good : Avoids V)
    (conn : IsPreconnected K) (sub : K ⊆ closure V)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 1 := by
  by_contra! hf
  exact straddle op good conn sub hx hy (by simp : dist x x < 1) hf (sub hx)

/-- Filter of sets containing a dense open set restricted to an open
neighbourhood of zero. The two open witnesses are kept separate. -/
def genericSmall (E : Type*) [NormedAddCommGroup E] : Filter E where
  sets := {s | ∃ N D : Set E, IsOpen N ∧ 0 ∈ N ∧ IsOpen D ∧ Dense D ∧ N ∩ D ⊆ s}
  univ_sets := ⟨univ,univ,isOpen_univ,mem_univ _,isOpen_univ,dense_univ,subset_univ _⟩
  sets_of_superset := by
    rintro s t ⟨n,d,no,h,dop,dd,hs⟩ st
    exact ⟨n,d,no,h,dop,dd,hs.trans st⟩
  inter_sets := by
    rintro s t ⟨n,d,no,h,dop,dd,hs⟩ ⟨m,e,mo,g,eop,ed,ht⟩
    refine ⟨n ∩ m, d ∩ e, no.inter mo, ⟨h,g⟩, dop.inter eop,
      dd.inter_of_isOpen_left ed dop, ?_⟩
    intro x hx
    exact ⟨hs ⟨hx.1.1,hx.2.1⟩,ht ⟨hx.1.2,hx.2.2⟩⟩

instance : (genericSmall E).NeBot := by
  constructor
  intro heq
  have h : (∅ : Set E) ∈ genericSmall E := by rw [heq]; exact mem_bot
  obtain ⟨N,D,no,n0,_,dd,hs⟩ := h
  obtain ⟨p,hp⟩ := dd.inter_open_nonempty N no ⟨0,n0⟩
  exact hs hp

theorem complete [Finite ι] (V : ι → Set E)
    (op : ∀ i, IsOpen (V i)) (good : ∀ i, Avoids (V i))
    (dense : Dense (⋃ i, V i)) :
    ∃ f : E → ι, (∀ x, x ∈ closure (V (f x))) ∧
      ∀ x y, dist x y = 1 → f x ≠ f y := by
  classical
  obtain ⟨u,hu⟩ := exists_ultrafilter_le (genericSmall E)
  have sel (x : E) : ∃ i, ∀ᶠ h in (u : Filter E), x+h ∈ V i := by
    have cover : ∀ᶠ h in (u : Filter E), x+h ∈ ⋃ i, V i := by
      let T := Homeomorph.addLeft x
      exact hu (show T ⁻¹' (⋃ i, V i) ∈ genericSmall E from
        ⟨univ,_,isOpen_univ,mem_univ _,(isOpen_iUnion op).preimage T.continuous,
          dense.preimage T.isOpenMap,inter_subset_right⟩)
    apply Classical.byContradiction
    intro h
    have neg : ∀ᶠ z in (u : Filter E), ∀ i, x+z ∉ V i := by
      refine eventually_all.mpr fun i => ?_
      apply Ultrafilter.frequently_iff_eventually.mp
      intro hall
      apply h
      exact ⟨i,hall.mono fun _ q => not_not.mp q⟩
    obtain ⟨z,hz,hneg⟩ := (cover.and neg).exists
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hneg i hi
  choose f hf using sel
  refine ⟨f,?_,?_⟩
  · intro x
    refine mem_closure_iff.mpr ?_
    intro N no nx
    have near : ∀ᶠ h in (u : Filter E), x+h ∈ N := by
      let T := Homeomorph.addLeft x
      have h0 : (0:E) ∈ T ⁻¹' N := by change x+0 ∈ N; simpa using nx
      exact hu (show T ⁻¹' N ∈ genericSmall E from
        ⟨_,univ,no.preimage T.continuous,h0,isOpen_univ,dense_univ,inter_subset_left⟩)
    obtain ⟨h,h1,h2⟩ := (near.and (hf x)).exists
    exact ⟨x+h,h1,h2⟩
  · intro x y d eq
    obtain ⟨h,hx,hy⟩ := ((hf x).and (hf y)).exists
    rw [eq] at hx
    exact good (f y) _ hx _ hy ((translates _ _ _).trans d)

/-- When the patches are disjoint all prescribed labels are retained. -/
theorem extend_patches [Finite ι] (V : ι → Set E)
    (op : ∀ i, IsOpen (V i)) (good : ∀ i, Avoids (V i))
    (disj : ∀ i j : ι, ∀ z ∈ V i, z ∈ V j → i = j)
    (dense : Dense (⋃ i, V i)) :
    ∃ f : E → ι, (∀ x, x ∈ closure (V (f x))) ∧
      (∀ x i, x ∈ V i → f x = i) ∧
      ∀ x y, dist x y = 1 → f x ≠ f y := by
  obtain ⟨f,hf,proper⟩ := complete V op good dense
  refine ⟨f,hf,?_,proper⟩
  intro x i hi
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (hf x) (V i) (op i) hi
  exact disj _ _ y hy' hy

end PlaneSix.Patches
