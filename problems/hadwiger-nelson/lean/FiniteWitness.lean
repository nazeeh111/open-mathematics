import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Fintype.Basic

/-!
A finite obstruction for any binary relation and a finite set of labels.
The ambient space can have any cardinality. No graph search oracle and no
measurability hypotheses are needed.
-/
namespace PlaneSix
open Filter
variable {E : Type*} {k : ℕ}

/-- A colouring of each finite vertex set would yield a colouring of the whole graph.
Here the finite graph is induced, with exactly the original relation on its points. -/
theorem finite_witness (R : E → E → Prop) (hk : 0 < k)
    (obstruction : ∀ c : E → Fin k, ∃ x y, R x y ∧ c x = c y) :
    ∃ V : Finset E, ∀ c : (↥V) → Fin k,
      ∃ x y : (↥V), R x.val y.val ∧ c x = c y := by
  classical
  apply Classical.byContradiction
  intro h
  have localColour (V : Finset E) :
      ∃ c : E → Fin k, ∀ x ∈ V, ∀ y ∈ V, R x y → c x ≠ c y := by
    have bad : ¬ ∀ c : (↥V) → Fin k, ∃ x y : (↥V), R x.val y.val ∧ c x = c y :=
      fun hc => h ⟨V, hc⟩
    obtain ⟨c,hc⟩ := not_forall.mp bad
    refine ⟨fun z => if hz : z ∈ V then c ⟨z,hz⟩ else ⟨0,hk⟩, ?_⟩
    intro x hx y hy edge eq
    simp only [dif_pos hx, dif_pos hy] at eq
    exact hc ⟨⟨x,hx⟩, ⟨y,hy⟩, edge, eq⟩
  choose f hf using localColour
  obtain ⟨u,hu⟩ := exists_ultrafilter_le (atTop : Filter (Finset E))
  have contains (x : E) : ∀ᶠ V in (u : Filter (Finset E)), x ∈ V := by
    apply hu
    exact (eventually_ge_atTop ({x} : Finset E)).mono fun _ hs =>
      hs (Finset.mem_singleton_self x)
  have sel (x : E) : ∃ i, ∀ᶠ V in (u : Filter (Finset E)), f V x = i := by
    apply Classical.byContradiction
    intro hmiss
    have neg : ∀ᶠ V in (u : Filter (Finset E)), ∀ i, f V x ≠ i := by
      refine eventually_all.mpr fun i => ?_
      apply Ultrafilter.frequently_iff_eventually.mp
      intro hn
      exact hmiss ⟨i,hn.mono fun _ q => not_not.mp q⟩
    obtain ⟨V,hV⟩ := neg.exists
    exact hV (f V x) rfl
  choose c hc using sel
  obtain ⟨x,y,hxy,e⟩ := obstruction c
  obtain ⟨V,⟨hx,hy⟩,a,b⟩ := (((contains x).and (contains y)).and ((hc x).and (hc y))).exists
  exact hf V x hx y hy hxy (a.trans (e.trans b.symm))

end PlaneSix
