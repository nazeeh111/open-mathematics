import Cubic.PackBalls

/-! Finding the second centre and its path, with no dependence on the spin
measures except for the values in the radius-four ball. -/

namespace Cubic.Stability.Packing
open Finset Edges
variable {V S : Type*} [Fintype V] [DecidableEq V] {E : Edges V} {w t : V}

def Good (E : Edges V) (w : V) : Prop :=
  ¬ InK33 E w ∧ ∀ v ∈ ball E w 4, E.deg v = 3 ∧ ¬ E.Tri v

/-- If every neighbour of u has neighbourhood N(w), then N(u), N(w)
are the two classes of a whole bipartite component. -/
private theorem different (he : E.Simple) (hg : Good E w) :
    ∃ u t v, E.Adj w u ∧ E.Adj t u ∧ w ≠ t ∧ ¬ E.Adj w t ∧ E.Adj t v ∧ ¬ E.Adj w v := by
  have hw := hg.2 w (ball_self E w 4)
  have cw : (E.nbr w).card = 3 := (card_nbr he w).trans hw.1
  have cn (a : V) (ha : a ∈ E.nbr w) : (E.nbr a).card = 3 :=
    (card_nbr he a).trans (hg.2 a (ball_step (ball_self E w 3) (mem_nbr.mp ha))).1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (E.nbr w).card by rw [cw]; decide)
  have hwu := mem_nbr.mp hu
  have diff : ∃ t ∈ E.nbr u, E.nbr t ≠ E.nbr w := by
    by_contra h
    have hs (a : V) (ha : a ∈ E.nbr u) : E.nbr a = E.nbr w :=
      Classical.byContradiction fun hn => h ⟨a,ha,hn⟩
    apply hg.1
    refine ⟨E.nbr u,E.nbr w,mem_nbr.mpr hwu.symm,cn u hu,cw,?_,hs,?_⟩
    · apply disjoint_left.mpr
      intro a ha hb
      rw [← hs a ha] at hb
      exact (mem_nbr.mp hb).ne he rfl
    · intro b hb
      have sub : E.nbr u ⊆ E.nbr b := by
        intro a ha
        rw [mem_nbr]
        apply Adj.symm
        rw [← mem_nbr, hs a ha]
        exact hb
      exact (eq_of_subset_of_card_le sub (by rw [cn u hu,cn b hb])).symm
  obtain ⟨t,ht,hne⟩ := diff
  have hut := mem_nbr.mp ht
  have ct : (E.nbr t).card = 3 :=
    (card_nbr he t).trans (hg.2 t (ball_step (ball_step (ball_self E w 2) hwu) hut)).1
  have hn : ¬ E.nbr t ⊆ E.nbr w :=
    fun sub => hne (eq_of_subset_of_card_le sub (by rw [cw,ct]))
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hn
  exact ⟨u,t,v,hwu,hut.symm,fun e => hne (congrArg E.nbr e.symm),
    fun h => hw.2 ⟨u,t,hwu,h,hut⟩,mem_nbr.mp hv,fun h => hv' (mem_nbr.mpr h)⟩

private theorem clean (hg : Good E w) {m : V → S → ℝ} {μ : S → ℝ}
    (hm : ∀ v ∈ ball E w 4, m v = μ) (ht : t ∈ ball E w 2) : Clean E m μ t := by
  intro v hv
  have h : v ∈ ball E w 4 := by
    rcases hv with rfl | h | ⟨a,ha,h⟩
    · exact ball_next (ball_next ht)
    · exact ball_next (ball_step ht h)
    · exact ball_step (ball_step ht ha) h
  exact ⟨(hg.2 v h).1,hm v h,(hg.2 v h).2⟩

/-- Try the path t-v-z. If all possible z lie in N(w), then v itself
is at distance two and the reverse orientation v-t-z works. Indeed
the two wings are disjoint pairs, so they cannot both lie in N(w). -/
theorem site (he : E.Simple) (hg : Good E w) (μ : S → ℝ) :
    ∃ t, ∀ m : V → S → ℝ, (∀ v ∈ ball E w 4, m v = μ) → Site E m μ w t := by
  obtain ⟨u,t,v,hwu,htu,hne,hwt,htv,hwv⟩ := different he hg
  have ht : t ∈ ball E w 2 := ball_step (ball_step (ball_self E w 0) hwu) htu.symm
  by_cases hsub : E.wing v t ⊆ E.nbr w
  · have dt := hg.2 t (ball_next (ball_next ht))
    have dv := hg.2 v (ball_next (ball_step ht htv))
    have cv : (E.wing v t).card = 2 := by rw [card_wing he htv.symm,dv.1]
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (E.wing v t).card by rw [cv]; decide)
    have hwa := mem_nbr.mp (hsub ha)
    have hva := (mem_wing.mp ha).2
    have dis : Disjoint (E.wing t v) (E.wing v t) := by
      apply disjoint_left.mpr
      exact fun b hb hb' => dt.2 ⟨v,b,htv,(mem_wing.mp hb).2,(mem_wing.mp hb').2⟩
    have hn : ¬ E.wing t v ⊆ E.nbr w := by
      intro sub
      have h := card_le_card (Finset.union_subset sub hsub)
      rw [card_union_of_disjoint dis,card_wing he htv,dt.1,cv,card_nbr he,
        (hg.2 w (ball_self E w 4)).1] at h
      omega
    obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hn
    obtain ⟨hzv,htz⟩ := mem_wing.mp hz
    have ne : w ≠ v := fun eq => hwt (eq.symm ▸ htv.symm)
    have hv : v ∈ ball E w 2 := ball_step (ball_step (ball_self E w 0) hwa) hva.symm
    exact ⟨v,fun _ hm => ⟨ne,hwv,⟨a,hwa,hva⟩,⟨t,z,htv.symm,htz,hzv,hwt,
      fun h => hz' (mem_nbr.mpr h)⟩,clean hg hm (ball_self E w 2),clean hg hm hv⟩⟩
  · obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hsub
    obtain ⟨hzt,hvz⟩ := mem_wing.mp hz
    exact ⟨t,fun _ hm => ⟨hne,hwt,⟨u,hwu,htu⟩,⟨v,z,htv,hvz,hzt,hwv,
      fun h => hz' (mem_nbr.mpr h)⟩,clean hg hm (ball_self E w 2),clean hg hm ht⟩⟩

end Cubic.Stability.Packing
