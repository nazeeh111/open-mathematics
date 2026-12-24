import Cubic.Shares
import Cubic.Triangles
import Cubic.NormPart

/-! The one-vertex induction step, including all changes in the isolated
vertex factors. Internal and external edges use different local inequalities. -/

noncomputable section
namespace Cubic
open Edges Finset

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
  {E : Edges V} {w u v : V} {κ σ : Price S} {η : ℝ}
  {m : V → S → ℝ} {μ : S → ℝ} {W : Matrix S S ℝ}

namespace Single

theorem after_valid (h : Normal W μ) (hv : Valid E m μ) (hc : E.Clear w) (x : S) :
    Valid (E.drop w) (after E W μ m w x) μ := by
  refine ⟨hv.simple.drop w, fun v => (deg_mono (drop_sub E w) v).trans (hv.capped v), ?_, ?_⟩
  · intro v i
    unfold after
    split
    · exact h.mass i
    split
    · exact tilt_nonneg h.nonneg (hv.nn v) x i
    exact hv.nn v i
  · intro v ht
    have hvw := tri_drop_ne ht
    have hn : ¬ E.Adj w v := fun h' => hc v h' ht
    rw [deg_drop_far hv.simple hvw hn, after, if_neg hvw, if_neg hn]
    exact hv.tri v (ht.mono (drop_sub E w))

theorem iso_estimate (h : Normal W μ) (hv : Valid E m μ) (hp : Prices κ μ)
    (hb : SingleBounds κ σ W μ η) (hr : 0 < E.deg w) (v : V) :
    Estimate (m w) (fun x => isoFee (E.drop w) (after E W μ m w x) v)
      (pIso E w v) (isoFee E m v * qIso κ E m w v) := by
  have hi : 0 ≤ isoFee E m v := by
    unfold isoFee
    split
    · exact sum_nonneg fun i _ => hv.nn v i
    exact zero_le_one
  by_cases hA : E.Adj w v
  · have hpos := hA.symm.pos
    have hne := (hA.ne hv.simple).symm
    have hd := deg_drop_adj hv.simple hA
    by_cases hz : (E.drop w).deg v = 0
    · have hv1 : E.deg v = 1 := by omega
      simp only [isoFee, pIso, qIso, after, hne, if_false, hA, hz, and_self, if_true,
        edgeFee, hv1, one_ne_zero, one_mul]
      exact ⟨fun x => sum_nonneg fun i _ => tilt_nonneg h.nonneg (hv.nn v) x i,
        hp.nn (hv.nn w) (hv.nn v) _ _, Or.inr ⟨E.deg w, hr, rfl,
          hb.leaf (hv.nn w) (hv.nn v) hr⟩⟩
    · simp only [isoFee, hz, hpos.ne', pIso, qIso, hA, and_false, if_false, mul_one]
      exact ⟨fun _ => zero_le_one, zero_le_one, Or.inl ⟨rfl, fun _ => rfl⟩⟩
  · have heq (x : S) : isoFee (E.drop w) (after E W μ m w x) v = isoFee E m v := by
      by_cases he : v = w
      · subst v
        simp [isoFee, after, deg_drop_self, hr.ne', h.prob]
      · simp [isoFee, after, he, hA, deg_drop_far hv.simple he hA]
    simp only [pIso, qIso, hA, false_and, if_false, mul_one]
    exact ⟨fun x => (heq x).symm ▸ hi, hi, Or.inl ⟨rfl, heq⟩⟩

/-- One extra factor for each triangle lost on deletion of w. -/
noncomputable def saving (E : Edges V) (w : V) (η : ℝ) (u v : V) : ℝ :=
  if E.Adj w u ∧ E.Adj w v then η else 1

noncomputable def adjusted (κ σ : Price S) (E : Edges V) (m : V → S → ℝ) (w : V) (η : ℝ) :
    V ⊕ (V × V) → ℝ :=
  Sum.elim (fun v => q κ σ E m w (.inl v))
    (fun e => saving E w η e.1 e.2 * q κ σ E m w (.inr e))

theorem adjusted_prod (hv : Valid E m μ) (hp : Prices κ μ) (hb : SingleBounds κ σ W μ η)
    (w : V) :
    (∏ i ∈ (univ : Finset V).disjSum (E.drop w), adjusted κ σ E m w η i) =
      η ^ (E.linkEdges w).card * bound κ E m := by
  have h : (∏ e ∈ E.drop w, saving E w η e.1 e.2) = η ^ (E.linkEdges w).card := by
    unfold saving linkEdges
    rw [← prod_filter, prod_const]
  rw [← total_fees hv hp hb w, prod_disj_sum, prod_disj_sum]
  change (∏ v, q κ σ E m w (.inl v)) *
    (∏ e ∈ E.drop w, saving E w η e.1 e.2 * q κ σ E m w (.inr e)) = _
  rw [prod_mul_distrib, h, mul_left_comm]

theorem edge_estimate_forward (h : Normal W μ) (hv : Valid E m μ) (hp : Prices κ μ)
    (hb : SingleBounds κ σ W μ η) (hmax : ∀ i, E.deg i ≤ E.deg w)
    (huv : (E.drop w).Adj u v) (hA : E.Adj w u) :
    Estimate (m w) (fun x => edgeFee κ (E.drop w) (after E W μ m w x) (u,v))
      (pEnd E w u + pEnd E w v)
      (saving E w η u v * (edgeFee κ E m (u,v) * (qEnd σ E m w u * qEnd σ E m w v))) := by
  obtain ⟨he, hne, hne'⟩ := adj_drop.mp huv
  have hu := deg_drop_adj hv.simple hA
  have hu2 : 2 ≤ E.deg u := by have := huv.pos; omega
  have hv1 := he.symm.pos
  by_cases hB : E.Adj w v
  · have hv' := deg_drop_adj hv.simple hB
    obtain ⟨dw,mw⟩ := hv.tri w ⟨u,v,hA,hB,he⟩
    obtain ⟨du,mu⟩ := hv.tri u ⟨w,v,hA.symm,he,hB⟩
    obtain ⟨dv,mv⟩ := hv.tri v ⟨w,u,hB.symm,he.symm,hA⟩
    simp only [saving, and_self, and_false, one_mul, pEnd, qEnd, edgeFee, after, hne, hne', if_false, hA, hB, if_true,
      hu, hv', dw, du, dv, mw, mu, mv]
    refine ⟨fun x => hp.nn (tilt_nonneg h.nonneg h.mass x) (tilt_nonneg h.nonneg h.mass x) _ _,
      mul_nonneg hb.discount (mul_nonneg (hp.nn h.mass h.mass _ _)
        (mul_nonneg (hb.nn h.mass h.mass _ _) (hb.nn h.mass h.mass _ _))),
      Or.inr ⟨3, by decide, ?_, hb.internal⟩⟩
    norm_num
  · have hv' := deg_drop_far hv.simple hne' hB
    simp only [saving, and_self, and_false, one_mul, pEnd, qEnd, edgeFee, after, hne, hne', if_false, hA, hB, if_true, hu,
      hv', add_zero, mul_one]
    exact ⟨fun x => hp.nn (tilt_nonneg h.nonneg (hv.nn u) x) (hv.nn v) _ _,
      mul_nonneg (hp.nn (hv.nn u) (hv.nn v) _ _) (hb.nn (hv.nn w) (hv.nn u) _ _),
      Or.inr ⟨E.deg w * (E.deg u - 1), Nat.mul_pos hA.pos (by omega), rfl,
        hb.path (hv.nn w) (hv.nn u) (hv.nn v) hu2 hv1 (hmax v)⟩⟩

theorem edge_estimate (h : Normal W μ) (hv : Valid E m μ) (hp : Prices κ μ)
    (hb : SingleBounds κ σ W μ η) (hmax : ∀ i, E.deg i ≤ E.deg w)
    (huv : (E.drop w).Adj u v) :
    Estimate (m w) (fun x => edgeFee κ (E.drop w) (after E W μ m w x) (u,v))
      (pEnd E w u + pEnd E w v)
      (saving E w η u v * (edgeFee κ E m (u,v) * (qEnd σ E m w u * qEnd σ E m w v))) := by
  by_cases hA : E.Adj w u
  · exact edge_estimate_forward h hv hp hb hmax huv hA
  by_cases hB : E.Adj w v
  · have rev (F : Edges V) (n : V → S → ℝ) : edgeFee κ F n (u,v) = edgeFee κ F n (v,u) :=
      hp.symm _ _ _ _
    have hs : saving E w η u v = saving E w η v u := by simp [saving,hA]
    simp_rw [hs, rev, add_comm (pEnd E w u), mul_comm (qEnd σ E m w u)]
    exact edge_estimate_forward h hv hp hb hmax huv.symm hB
  · obtain ⟨_,hne,hne'⟩ := adj_drop.mp huv
    simp only [saving, false_and, one_mul, edgeFee, pEnd, qEnd, after, hne, hne', hA, hB, if_false, mul_one, add_zero,
      deg_drop_far hv.simple hne hA, deg_drop_far hv.simple hne' hB]
    exact ⟨fun _ => hp.nn (hv.nn u) (hv.nn v) _ _, hp.nn (hv.nn u) (hv.nn v) _ _,
      Or.inl ⟨rfl, fun _ => rfl⟩⟩

theorem average_bound (h : Normal W μ) (hv : Valid E m μ) (hp : Prices κ μ)
    (hb : SingleBounds κ σ W μ η) (hprod : ProductRule (V ⊕ (V × V)) S)
    (hr : 0 < E.deg w) (hmax : ∀ i, E.deg i ≤ E.deg w) :
    (∑ x, m w x * bound κ (E.drop w) (after E W μ m w x)) ≤
      η ^ (E.linkEdges w).card * bound κ E m := by
  simp_rw [← factors_prod κ (E.drop w)]
  rw [← adjusted_prod hv hp hb w]
  refine hprod _ _ (fun i x => factors κ (E.drop w) (after E W μ m w x) i)
    (p E w) _ (hv.nn w) ?_ (sum_weights hv.simple hr)
  intro i hi
  cases i with
  | inl v => exact iso_estimate h hv hp hb hr v
  | inr e =>
    rcases e with ⟨u,v⟩
    exact edge_estimate h hv hp hb hmax (u := u) (v := v) (Or.inl (inr_mem_disjSum.mp hi))

end Single

theorem one_step (h : Normal W μ) (hv : Valid E m μ) (hp : Prices κ μ)
    (hb : SingleBounds κ σ W μ η) (hprod : ProductRule (V ⊕ (V × V)) S)
    (hr : 0 < E.deg w) (hmax : ∀ i, E.deg i ≤ E.deg w) (hc : E.Clear w)
    (ih : ∀ (F : Edges V) (n : V → S → ℝ), F.card < E.card → Valid F n μ →
      part F W n ≤ η ^ F.triangles.card * bound κ F n) :
    part E W m ≤ η ^ E.triangles.card * bound κ E m := by
  have hlt : (E.drop w).card < E.card := by have := card_drop E w; omega
  rw [part_drop hv.simple h.symm h.prob m w]
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (ih _ _ hlt (Single.after_valid h hv hc x)) (hv.nn w x)) ?_
  simp only [mul_left_comm (m w _) (η ^ _), ← mul_sum]
  rw [triangles_drop hv.simple w, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Single.average_bound h hv hp hb hprod hr hmax)
    (pow_nonneg hb.discount _)

end Cubic
