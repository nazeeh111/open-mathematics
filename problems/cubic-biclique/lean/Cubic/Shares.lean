import Cubic.Facts
import Cubic.Estimates

/-! Accounting for one deletion. At every neighbour either the new isolated
vertex receives the entire old incident factor or the remaining edges share
it equally. The same decomposition gives the reciprocal Hölder exponents. -/
noncomputable section
namespace Cubic.Single
open Finset Edges

variable {V S : Type*} [DecidableEq V] [Fintype V] [Fintype S]
variable {E : Edges V} {w u v : V} {κ σ : Price S} {η : ℝ}
  {m : V → S → ℝ} {μ : S → ℝ} {W : Matrix S S ℝ}

noncomputable def pIso (E : Edges V) (w v : V) : ℝ :=
  if E.Adj w v ∧ (E.drop w).deg v = 0 then 1 / (E.deg w : ℝ) else 0

noncomputable def pEnd (E : Edges V) (w v : V) : ℝ :=
  if E.Adj w v then 1 / ((E.deg w * (E.drop w).deg v : ℕ) : ℝ) else 0

noncomputable def qIso (κ : Price S) (E : Edges V) (m : V → S → ℝ) (w v : V) : ℝ :=
  if E.Adj w v ∧ (E.drop w).deg v = 0 then edgeFee κ E m (w,v) else 1

noncomputable def qEnd (σ : Price S) (E : Edges V) (m : V → S → ℝ) (w v : V) : ℝ :=
  if E.Adj w v then edgeFee σ E m (w,v) else 1

noncomputable def p (E : Edges V) (w : V) : V ⊕ (V × V) → ℝ :=
  Sum.elim (pIso E w) (fun e => pEnd E w e.1 + pEnd E w e.2)

noncomputable def q (κ σ : Price S) (E : Edges V) (m : V → S → ℝ) (w : V) : V ⊕ (V × V) → ℝ :=
  Sum.elim (fun v => isoFee E m v * qIso κ E m w v)
    (fun e => edgeFee κ E m e * (qEnd σ E m w e.1 * qEnd σ E m w e.2))

noncomputable def factors (κ : Price S) (E : Edges V) (m : V → S → ℝ) : V ⊕ (V × V) → ℝ :=
  Sum.elim (isoFee E m) (edgeFee κ E m)

theorem factors_prod (κ : Price S) (E : Edges V) (m : V → S → ℝ) :
    (∏ i ∈ (univ : Finset V).disjSum E, factors κ E m i) = bound κ E m := by
  rw [prod_disj_sum]
  rfl

omit [Fintype V] in
theorem weight_split (E : Edges V) (w v : V) :
    pIso E w v + (E.drop w).deg v • pEnd E w v =
    if E.Adj w v then 1 / (E.deg w : ℝ) else 0 := by
  by_cases h : E.Adj w v
  · by_cases hz : (E.drop w).deg v = 0
    · simp [pIso, pEnd, h, hz]
    · have hz' : ((E.drop w).deg v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
      simp only [pIso, pEnd, h, hz, and_false, if_false, if_true, zero_add, nsmul_eq_mul,
        Nat.cast_mul, one_div, mul_inv_rev]
      rw [← mul_assoc, mul_inv_cancel₀ hz', one_mul]
  · simp [pIso, pEnd, h]

theorem sum_weights (he : E.Simple) (hr : 0 < E.deg w) :
    (∑ i ∈ (univ : Finset V).disjSum (E.drop w), p E w i) = 1 := by
  rw [sum_disj_sum]
  change (∑ v, pIso E w v) + ∑ e ∈ E.drop w, (pEnd E w e.1 + pEnd E w e.2) = 1
  rw [sum_ends (he.drop w) (pEnd E w), ← sum_add_distrib]
  simp_rw [weight_split]
  rw [← sum_filter, sum_const]
  change (E.nbr w).card • (1 / (E.deg w : ℝ)) = 1
  rw [card_nbr he, nsmul_eq_mul, one_div, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne')]

theorem fee_split (hv : Valid E m μ) (hb : SingleBounds κ σ W μ η) (w v : V) :
    qIso κ E m w v * qEnd σ E m w v ^ (E.drop w).deg v =
    if E.Adj w v then edgeFee κ E m (w,v) else 1 := by
  by_cases h : E.Adj w v
  · by_cases hz : (E.drop w).deg v = 0
    · simp [qIso, qEnd, h, hz]
    · have hd := deg_drop_adj hv.simple h
      have h2 : 2 ≤ E.deg v := by omega
      simp only [qIso, qEnd, h, hz, and_false, if_false, if_true, one_mul]
      rw [hd]
      exact hb.split (r := E.deg w) (hv.nn w) (hv.nn v) h2
  · simp [qIso, qEnd, h]

omit [Fintype S] in
theorem incident_fees (he : E.Simple) (hp : Prices κ μ) (m : V → S → ℝ) (w : V) :
    (∏ e ∈ E.inc w, edgeFee κ E m e) =
      ∏ v, if E.Adj w v then edgeFee κ E m (w,v) else 1 := by
  rw [← prod_filter]
  change _ = ∏ v ∈ E.nbr w, edgeFee κ E m (w,v)
  rw [← prod_inc he w (fun v => edgeFee κ E m (w,v))]
  apply prod_congr rfl
  rintro ⟨a,b⟩ hab
  obtain ⟨he', hw⟩ := mem_filter.mp hab
  have hn : a ≠ b := (he _ he').1
  change a = w ∨ b = w at hw
  rcases hw with rfl | rfl
  · simp [other]
  · simp only [other, hn, if_false]
    exact hp.symm _ _ _ _

theorem total_fees (hv : Valid E m μ) (hp : Prices κ μ) (hb : SingleBounds κ σ W μ η)
    (w : V) :
    (∏ i ∈ (univ : Finset V).disjSum (E.drop w), q κ σ E m w i) = bound κ E m := by
  rw [prod_disj_sum]
  change (∏ v, isoFee E m v * qIso κ E m w v) *
    (∏ e ∈ E.drop w, edgeFee κ E m e * (qEnd σ E m w e.1 * qEnd σ E m w e.2)) = _
  rw [prod_mul_distrib, prod_mul_distrib, prod_ends (hv.simple.drop w) (qEnd σ E m w)]
  have hc : (∏ v, qIso κ E m w v) * (∏ v, qEnd σ E m w v ^ (E.drop w).deg v)
      = ∏ e ∈ E.inc w, edgeFee κ E m e := by
    rw [← prod_mul_distrib, incident_fees hv.simple hp m w]
    exact prod_congr rfl fun v _ => fee_split hv hb w v
  have hd : E.filter (fun e => ¬ (e.1 = w ∨ e.2 = w)) = E.drop w := by
    ext e
    simp [not_or]
  have hs := prod_filter_mul_prod_filter_not E (fun e => e.1 = w ∨ e.2 = w) (edgeFee κ E m)
  rw [hd] at hs
  change (∏ e ∈ E.inc w, edgeFee κ E m e) * _ = _ at hs
  rw [← hc] at hs
  unfold bound
  rw [← hs]
  ac_rfl

end Cubic.Single
