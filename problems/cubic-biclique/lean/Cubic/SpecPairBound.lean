import Cubic.SpecPairDrop
import Cubic.SpecPairPrice

/-!
Factor the old and new bounds over the same unaffected edges and isolated
vertices. This avoids division by edge prices or by vertex masses.
-/

noncomputable section
namespace Cubic.PairStep

open Finset Edges

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
  {E : Edges V} {W : Matrix S S ℝ} {μ : S → ℝ} {m : V → S → ℝ} {w t : V}
  {κ : Price S}

/-- Product of the factors that are unchanged for every choice of spins. -/
noncomputable def fixedPrice (κ : Price S) (E : Edges V) (m : V → S → ℝ) (w t : V) : ℝ :=
  (∏ v, isoFee E m v) *
    ∏ e ∈ outside (residual E w t) (E.wing w t ∪ E.wing t w), edgeFee κ E m e

lemma fixed_nonneg (hv : Valid E m μ) (hp : Prices κ μ) : 0 ≤ fixedPrice κ E m w t := by
  apply mul_nonneg
  · apply prod_nonneg
    intro v _
    unfold isoFee
    split
    · exact sum_nonneg fun i _ => hv.nn v i
    · exact zero_le_one
  · exact prod_nonneg fun _ _ => hp.nn (hv.nn _) (hv.nn _) _ _

variable (hv : Valid E m μ) (hpair : E.Pair w t)
include hv hpair

omit [Fintype S] in
private lemma profile_old : Profile (residual E w t) E (E.wing w t) (E.wing t w) m μ μ μ 3 := by
  constructor
  · exact fun v hv' => hv.tri v (wing_tri hpair (mem_union_left _ hv'))
  · exact fun v hv' => hv.tri v (wing_tri hpair (mem_union_right _ hv'))
  · intro u hu v _ ha
    exact hv.tri v (hpair.closed u v (wing_tri hpair hu) (ha.mono (residual_sub _ _ _)))

omit [Fintype S] in
private lemma profile_new (W : Matrix S S ℝ) (x y : S) :
    Profile (residual E w t) (residual E w t) (E.wing w t) (E.wing t w)
      (shifted E W μ m w t x y) μ (tilt W μ x) (tilt W μ y) 2 := by
  constructor
  · intro v h
    exact ⟨deg_wing hv hpair (mem_union_left _ h), by rw [shifted, if_pos h]⟩
  · intro v h
    have hl : v ∉ E.wing w t := disjoint_left.mp hpair.separate.symm h
    exact ⟨deg_wing hv hpair (mem_union_right _ h), by rw [shifted, if_neg hl, if_pos h]⟩
  · intro u hu v hv' ha
    obtain ⟨_,_,_,hvw,hvt⟩ := residual_adj ha
    rw [deg_far hv.simple hv' hvw hvt, shifted_far hv']
    exact (profile_old hv hpair).outer u hu v hv' ha

omit [Fintype S] in
private lemma removed_price (κ : Price S) :
    (∏ e ∈ E \ residual E w t, edgeFee κ E m e) = κ μ μ 3 3 ^ 5 := by
  have hc : (E \ residual E w t).card = 5 := by
    rw [card_sdiff (residual_sub _ _ _), ← residual_card hv hpair]
    omega
  have hfee (e : V × V) (he : e ∈ E \ residual E w t) : edgeFee κ E m e = κ μ μ 3 3 := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have ha : E.Adj e.1 e.2 := Or.inl he
    have hit : e.1 = w ∨ e.1 = t ∨ e.2 = w ∨ e.2 = t := by
      simp only [residual, mem_drop] at hn
      tauto
    have ht : E.Tri e.1 ∨ E.Tri e.2 := by
      rcases hit with h | h | h | h
      · exact Or.inl (h.symm ▸ hpair.left)
      · exact Or.inl (h.symm ▸ hpair.right)
      · exact Or.inr (h.symm ▸ hpair.left)
      · exact Or.inr (h.symm ▸ hpair.right)
    have h₁ : E.Tri e.1 := ht.elim id (fun h => hpair.closed _ _ h ha.symm)
    have h₂ := hpair.closed _ _ h₁ ha
    rw [edgeFee, (hv.tri _ h₁).1, (hv.tri _ h₂).1, (hv.tri _ h₁).2, (hv.tri _ h₂).2]
  rw [prod_congr rfl hfee, prod_const, hc]

private lemma isolated_unchanged (h : Normal W μ) (x y : S) (v : V) :
    isoFee (residual E w t) (shifted E W μ m w t x y) v = isoFee E m v := by
  by_cases hn : v ∈ E.wing w t ∪ E.wing t w
  · simp [isoFee, deg_wing hv hpair hn, (hv.tri v (wing_tri hpair hn)).1]
  rw [isoFee, shifted_far hn, isoFee]
  by_cases hw : v = w
  · subst v
    rw [(hv.tri w hpair.left).1, (hv.tri w hpair.left).2, h.prob]
    simp
  by_cases ht : v = t
  · subst v
    rw [(hv.tri t hpair.right).1, (hv.tri t hpair.right).2, h.prob]
    simp
  rw [deg_far hv.simple hn hw ht]

omit [Fintype S] hpair in
private lemma outside_unchanged (κ : Price S) (W : Matrix S S ℝ) (x y : S)
    (e : V × V) (he : e ∈ outside (residual E w t) (E.wing w t ∪ E.wing t w)) :
    edgeFee κ (residual E w t) (shifted E W μ m w t x y) e = edgeFee κ E m e := by
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp he
  have ha : (residual E w t).Adj e.1 e.2 := Or.inl he
  obtain ⟨_,ha,hb,hc,hd⟩ := residual_adj ha
  rw [edgeFee, edgeFee, deg_far hv.simple h₁ ha hb, deg_far hv.simple h₂ hc hd,
    shifted_far h₁, shifted_far h₂]

lemma bound_before (hp : Prices κ μ) :
    bound κ E m = fixedPrice κ E m w t *
      κ μ μ 3 3 ^ (11 - crossCount (residual E w t) (E.wing w t) (E.wing t w)) := by
  have hc := pair_counts hv hpair
  rw [bound, ← prod_sdiff (residual_sub E w t), removed_price hv hpair,
    split_product hp hc (profile_old hv hpair), fixedPrice,
    ← price_power κ μ hc.le_two]
  ring

lemma bound_after (h : Normal W μ) (hp : Prices κ μ) (x y : S) :
    bound κ (residual E w t) (shifted E W μ m w t x y) =
      fixedPrice κ E m w t * localPrice κ μ (tilt W μ x) (tilt W μ y) 2
        (crossCount (residual E w t) (E.wing w t) (E.wing t w)) := by
  rw [bound, prod_congr rfl (fun v _ => isolated_unchanged hv hpair h x y v),
    split_product hp (pair_counts hv hpair) (profile_new hv hpair W x y),
    prod_congr rfl (outside_unchanged hv κ W x y), fixedPrice, mul_assoc]

end Cubic.PairStep
