import Cubic.SpecPairCount
import Cubic.NormPart

/-! The residual graph, its degrees and its measures after conditioning on the
two adjacent vertices w and t. -/

noncomputable section
namespace Cubic.PairStep

open Finset Edges

variable {V S : Type*} [DecidableEq V]

noncomputable abbrev residual (E : Edges V) (w t : V) : Edges V := (E.drop w).drop t

variable {E : Edges V} {w t u v : V}

lemma residual_sub (E : Edges V) (w t : V) : residual E w t ⊆ E :=
  Subset.trans (drop_sub _ _) (drop_sub _ _)

lemma residual_adj (ha : (residual E w t).Adj u v) :
    E.Adj u v ∧ u ≠ w ∧ u ≠ t ∧ v ≠ w ∧ v ≠ t := by
  obtain ⟨h,hu,hv⟩ := adj_drop.mp ha
  obtain ⟨h,hu',hv'⟩ := adj_drop.mp h
  exact ⟨h,hu',hu,hv',hv⟩

variable [Fintype V] {W : Matrix S S ℝ} {μ : S → ℝ} {m : V → S → ℝ}

/-- The tilts are confined to disjoint pairs of neighbours. -/
noncomputable def shifted (E : Edges V) (W : Matrix S S ℝ) (μ : S → ℝ) (m : V → S → ℝ)
    (w t : V) (x y : S) (v : V) : S → ℝ :=
  if v ∈ E.wing w t then tilt W μ x else if v ∈ E.wing t w then tilt W μ y else m v

lemma shifted_far (hu : u ∉ E.wing w t ∪ E.wing t w) (W : Matrix S S ℝ)
    (μ : S → ℝ) (m : V → S → ℝ) (x y : S) : shifted E W μ m w t x y u = m u := by
  rw [mem_union, not_or] at hu
  rw [shifted, if_neg hu.1, if_neg hu.2]

private lemma wing_info (he : E.Simple) (hd : Disjoint (E.wing w t) (E.wing t w))
    (hu : u ∈ E.wing w t) : u ≠ w ∧ u ≠ t ∧ E.Adj w u ∧ ¬ E.Adj t u := by
  obtain ⟨hut, hw⟩ := mem_wing.mp hu
  have huw := (hw.ne he).symm
  exact ⟨huw, hut, hw, fun h => disjoint_left.mp hd hu (mem_wing.mpr ⟨huw,h⟩)⟩

lemma not_center (he : E.Simple) (hu : u ∈ E.wing w t ∪ E.wing t w) : u ≠ w ∧ u ≠ t := by
  rcases mem_union.mp hu with h | h
  · obtain ⟨h₁,h₂⟩ := mem_wing.mp h
    exact ⟨(h₂.ne he).symm,h₁⟩
  · obtain ⟨h₁,h₂⟩ := mem_wing.mp h
    exact ⟨h₁,(h₂.ne he).symm⟩

private lemma far_info (hu : u ∉ E.wing w t ∪ E.wing t w) (hw : u ≠ w) (ht : u ≠ t) :
    ¬ E.Adj w u ∧ ¬ E.Adj t u := by
  simpa [hw, ht] using hu

lemma deg_far (he : E.Simple) (hu : u ∉ E.wing w t ∪ E.wing t w)
    (hw : u ≠ w) (ht : u ≠ t) : (residual E w t).deg u = E.deg u := by
  obtain ⟨ha,hb⟩ := far_info hu hw ht
  rw [residual, deg_drop_far (he.drop w) ht (fun h => hb (adj_drop.mp h).1),
    deg_drop_far he hw ha]

lemma wing_tri (hpair : E.Pair w t) (hu : u ∈ E.wing w t ∪ E.wing t w) : E.Tri u := by
  rcases mem_union.mp hu with h | h
  · exact hpair.closed w u hpair.left (mem_wing.mp h).2
  · exact hpair.closed t u hpair.right (mem_wing.mp h).2

lemma adjacent_kept (he : E.Simple) (hu : u ∈ E.wing w t ∪ E.wing t w)
    (hv : v ∈ E.wing w t ∪ E.wing t w) (ha : E.Adj u v) :
    (residual E w t).Adj u v := by
  obtain ⟨huw,hut⟩ := not_center he hu
  obtain ⟨hvw,hvt⟩ := not_center he hv
  exact adj_drop.mpr ⟨adj_drop.mpr ⟨ha,huw,hvw⟩,hut,hvt⟩

variable (hv : Valid E m μ) (hpair : E.Pair w t)
include hv hpair

lemma deg_wing (hu : u ∈ E.wing w t ∪ E.wing t w) : (residual E w t).deg u = 2 := by
  have hd := (hv.tri u (wing_tri hpair hu)).1
  rcases mem_union.mp hu with h | h
  · obtain ⟨_,hut,ha,hb⟩ := wing_info hv.simple hpair.separate h
    rw [residual, deg_drop_far (hv.simple.drop w) hut (fun h => hb (adj_drop.mp h).1),
      deg_drop_adj hv.simple ha, hd]
  · obtain ⟨_,huw,ha,hb⟩ := wing_info hv.simple hpair.separate.symm h
    rw [residual, deg_drop_adj (hv.simple.drop w)
      (adj_drop.mpr ⟨ha,(hpair.join.ne hv.simple).symm,huw⟩), deg_drop_far hv.simple huw hb, hd]

lemma pair_counts : Counts (residual E w t) (E.wing w t) (E.wing t w) := by
  apply counts ((hv.simple.drop w).drop t) hpair.separate
  · rw [card_wing hv.simple hpair.join, (hv.tri w hpair.left).1]
  · rw [card_wing hv.simple hpair.join.symm, (hv.tri t hpair.right).1]
  · intro i hi j hj hn
    exact adjacent_kept hv.simple (mem_union_left _ hi) (mem_union_left _ hj)
      (hpair.left_complete i hi j hj hn)
  · intro i hi j hj hn
    exact adjacent_kept hv.simple (mem_union_right _ hi) (mem_union_right _ hj)
      (hpair.right_complete i hi j hj hn)
  · exact fun _ h => deg_wing hv hpair (mem_union_left _ h)
  · exact fun _ h => deg_wing hv hpair (mem_union_right _ h)

lemma residual_card : (residual E w t).card + 5 = E.card := by
  have hw := card_drop E w
  have ht := card_drop (E.drop w) t
  rw [(hv.tri w hpair.left).1] at hw
  rw [deg_drop_adj hv.simple hpair.join, (hv.tri t hpair.right).1] at ht
  unfold residual
  omega

private lemma after_after (W : Matrix S S ℝ) (x y : S) :
    after (E.drop w) W μ (after E W μ m w x) t y = shifted E W μ m w t x y := by
  funext u
  by_cases hl : u ∈ E.wing w t
  · obtain ⟨huw,hut,ha,hb⟩ := wing_info hv.simple hpair.separate hl
    have hm := (hv.tri u (wing_tri hpair (mem_union_left _ hl))).2
    simp [shifted, after, hl, huw, hut, ha, hb, hm]
  by_cases hr : u ∈ E.wing t w
  · obtain ⟨hut,huw,ha,hb⟩ := wing_info hv.simple hpair.separate.symm hr
    have hm := (hv.tri u (wing_tri hpair (mem_union_right _ hr))).2
    simp [shifted, after, hl, hr, huw, hut, ha, hb, hm, (hpair.join.ne hv.simple).symm]
  have hn : u ∉ E.wing w t ∪ E.wing t w := by rw [mem_union]; tauto
  rw [shifted_far hn]
  by_cases hw : u = w
  · subst u
    simp [after, hpair.join.ne hv.simple, (hv.tri w hpair.left).2]
  by_cases ht : u = t
  · subst u
    simp [after, (hv.tri t hpair.right).2]
  obtain ⟨ha,hb⟩ := far_info hn hw ht
  simp [after, hw, ht, ha, hb]

variable [Fintype S]

lemma shifted_valid (h : Normal W μ) (x y : S) :
    Valid (residual E w t) (shifted E W μ m w t x y) μ := by
  refine ⟨hv.simple.mono (residual_sub _ _ _),
    fun v => (deg_mono (residual_sub _ _ _) v).trans (hv.capped v), ?_, ?_⟩
  · intro v i
    unfold shifted
    split
    · exact tilt_nonneg h.nonneg h.mass x i
    split
    · exact tilt_nonneg h.nonneg h.mass y i
    · exact hv.nn v i
  · intro v ht
    have hn : v ∉ E.wing w t ∪ E.wing t w := fun h' => hpair.clears v h' ht
    have hw : v ≠ w := tri_drop_ne (ht.mono (drop_sub _ _))
    rw [deg_far hv.simple hn hw (tri_drop_ne ht), shifted_far hn]
    exact hv.tri v (ht.mono (residual_sub _ _ _))

lemma part_two (h : Normal W μ) :
    part E W m = ∑ x, μ x * ∑ y, μ y * W x y *
      part (residual E w t) W (shifted E W μ m w t x y) := by
  rw [part_drop hv.simple h.symm h.prob m w, (hv.tri w hpair.left).2]
  apply sum_congr rfl
  intro x _
  rw [part_drop (hv.simple.drop w) h.symm h.prob _ t]
  have hm : after E W μ m w x t = tilt W μ x := by
    rw [after, if_neg (hpair.join.ne hv.simple).symm, if_pos hpair.join, (hv.tri t hpair.right).2]
  simp only [hm, after_after hv hpair, tilt, residual]

end Cubic.PairStep
