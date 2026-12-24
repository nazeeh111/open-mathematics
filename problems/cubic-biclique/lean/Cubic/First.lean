import Cubic.PackingDefs
import Cubic.Single
import Cubic.Affinity

/-! In the first deletion of Section 5.2 all moving edge prices are
the same. The ratio of the products is the one-spin density b(x). -/
noncomputable section
namespace Cubic.Stability
open Edges Finset Single Pair

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
  {E : Edges V} {w t u v : V} {κ σ : Price S} {η : ℝ}
  {W : Matrix S S ℝ} {μ : S → ℝ} {m : V → S → ℝ}

/-- Power identities used at clean sites. -/
structure Fees (κ σ : Price S) (W : Matrix S S ℝ) (μ : S → ℝ) (η : ℝ) : Prop where
  normal : Normal W μ
  price : Prices κ μ
  single : SingleBounds κ σ W μ η
  pos : 0 < K W μ
  base : κ μ μ 3 3 ^ 9 = K W μ
  once : ∀ x, κ (tilt W μ x) μ 2 3 ^ 6 = outer W μ x
  twice : ∀ x y, κ (tilt W (tilt W μ x) y) μ 1 3 ^ 3 = joint W μ x y

theorem Fees.cost_six (a : Fees κ σ W μ η) :
    (κ μ μ 3 3 * σ μ μ 3 3) ^ 6 = K W μ := by
  have h2 : σ μ μ 3 3 ^ 2 = κ μ μ 3 3 :=
    a.single.split a.normal.mass a.normal.mass (by decide : 2 ≤ 3)
  rw [mul_pow, show σ μ μ 3 3 ^ 6 = (σ μ μ 3 3 ^ 2) ^ 3 from pow_mul _ 2 3,
    h2, ← pow_add]
  exact a.base

theorem Fees.cost_three (a : Fees κ σ W μ η) (x : S) :
    (κ (tilt W μ x) μ 2 3 * σ μ (tilt W μ x) 3 2) ^ 3 = outer W μ x := by
  have h1 := a.single.split (r := 3) a.normal.mass
    (tilt_nonneg a.normal.nonneg a.normal.mass x) (by decide : 2 ≤ 2)
  simp only [Nat.reduceSub,pow_one] at h1
  rw [h1, a.price.symm μ (tilt W μ x), ← pow_two, ← pow_mul]
  exact a.once x

private theorem local_price (a : Fees κ σ W μ η) (x : S) :
    κ (tilt W μ x) μ 2 3 = marginal W μ x ^ (1 / 6 : ℝ) *
      (κ μ μ 3 3 * σ μ μ 3 3) := by
  have h₁ := a.normal.mass
  have h₂ := tilt_nonneg a.normal.nonneg h₁ x
  have hb : 0 ≤ marginal W μ x := div_nonneg (outer_nonneg a.normal x) a.pos.le
  have he : (marginal W μ x ^ (1 / 6 : ℝ)) ^ 6 = marginal W μ x := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hb (by decide : (6 : ℕ) ≠ 0)
  apply (pow_left_inj₀ (a.price.nn h₂ h₁ 2 3)
    (mul_nonneg (Real.rpow_nonneg hb _)
      (mul_nonneg (a.price.nn h₁ h₁ _ _) (a.single.nn h₁ h₁ _ _)))
    (by decide : (6 : ℕ) ≠ 0)).mp
  rw [mul_pow, a.once, he, a.cost_six, marginal, div_mul_cancel₀ _ a.pos.ne']

private theorem clean_forward (a : Fees κ σ W μ η) (hv : Valid E m μ)
    (h : Clean E m μ w) (x : S) (huv : (E.drop w).Adj u v) (hu : E.Adj w u) :
    edgeFee κ (E.drop w) (after E W μ m w x) (u,v) =
      marginal W μ x ^ (pEnd E w u + pEnd E w v) *
        (edgeFee κ E m (u,v) * (qEnd σ E m w u * qEnd σ E m w v)) := by
  obtain ⟨he,huw,hvw⟩ := adj_drop.mp huv
  obtain ⟨dw,mw,nt⟩ := h w (.inl rfl)
  obtain ⟨du,mu,_⟩ := h u (.inr (.inl hu))
  obtain ⟨dv,mv,_⟩ := h v (.inr (.inr ⟨u,hu,he⟩))
  have hn : ¬ E.Adj w v := fun hv' => nt ⟨u,v,hu,hv',he⟩
  simp only [edgeFee,after,pEnd,qEnd,huw,hvw,hu,hn,if_true,if_false,mul_one,add_zero,
    deg_drop_adj hv.simple hu, deg_drop_far hv.simple hvw hn,dw,du,dv,mw,mu,mv]
  norm_num
  exact local_price a x

private theorem clean_edge (a : Fees κ σ W μ η) (hv : Valid E m μ)
    (h : Clean E m μ w) (x : S) (huv : (E.drop w).Adj u v) :
    edgeFee κ (E.drop w) (after E W μ m w x) (u,v) =
      marginal W μ x ^ (pEnd E w u + pEnd E w v) *
        (edgeFee κ E m (u,v) * (qEnd σ E m w u * qEnd σ E m w v)) := by
  by_cases hu : E.Adj w u
  · exact clean_forward a hv h x huv hu
  by_cases hv' : E.Adj w v
  · have rev (F : Edges V) (n : V → S → ℝ) : edgeFee κ F n (u,v) = edgeFee κ F n (v,u) :=
      a.price.symm _ _ _ _
    simp_rw [rev, add_comm (pEnd E w u), mul_comm (qEnd σ E m w u)]
    exact clean_forward a hv h x huv.symm hv'
  obtain ⟨_,huw,hvw⟩ := adj_drop.mp huv
  simp only [edgeFee,after,pEnd,qEnd,huw,hvw,hu,hv',if_false,mul_one,add_zero,
    deg_drop_far hv.simple huw hu, deg_drop_far hv.simple hvw hv',Real.rpow_zero,one_mul]

private theorem clean_iso (a : Fees κ σ W μ η) (hv : Valid E m μ)
    (h : Clean E m μ w) (x : S) (v : V) :
    isoFee (E.drop w) (after E W μ m w x) v =
      marginal W μ x ^ pIso E w v * (isoFee E m v * qIso κ E m w v) := by
  by_cases hw : E.Adj w v
  · have hd := (h v (.inr (.inl hw))).1
    simp [isoFee,pIso,qIso,hw,deg_drop_adj hv.simple hw,hd]
  by_cases hne : v = w
  · subst v
    have hd := (h w (.inl rfl)).1
    simp [isoFee,pIso,qIso,hw,deg_drop_self,hd,after,a.normal.prob]
  simp [isoFee,pIso,qIso,hw,deg_drop_far hv.simple hne hw,after,hne]

theorem first_shift (a : Fees κ σ W μ η) (hv : Valid E m μ)
    (h : Clean E m μ w) {x : S} (hx : 0 < μ x) :
    bound κ (E.drop w) (after E W μ m w x) = marginal W μ x * bound κ E m := by
  let t := (univ : Finset V).disjSum (E.drop w)
  have hp : 0 < E.deg w := by rw [(h w (.inl rfl)).1]; decide
  have eq (i : V ⊕ (V × V)) (hi : i ∈ t) :
      factors κ (E.drop w) (after E W μ m w x) i =
        marginal W μ x ^ p E w i * q κ σ E m w i := by
    rcases i with v | ⟨u,v⟩
    · exact clean_iso a hv h x v
    · exact clean_edge a hv h x (u := u) (v := v) (.inl (inr_mem_disjSum.mp hi))
  rw [← factors_prod, ← total_fees hv a.price a.single w, prod_congr rfl eq,
    prod_mul_distrib, ← Real.rpow_sum_of_pos (marginal_pos a.normal a.pos hx)]
  have hsum : ∑ i ∈ t, p E w i = 1 := sum_weights hv.simple hp
  rw [hsum,Real.rpow_one]

end Cubic.Stability
