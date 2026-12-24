import Cubic.Exposure

/-! The second deletion saves a multiplier depending on the first
spin. Averaging over that spin yields the constant ρ of (5.1). -/
noncomputable section
namespace Cubic.Stability
open Edges Finset Single

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
  {E : Edges V} {w t : V} {κ σ : Price S} {η : ℝ}
  {W : Matrix S S ℝ} {μ : S → ℝ} {m : V → S → ℝ}

omit [Fintype V] in
private theorem no_link (hn : ¬ E.Tri t) : (E.linkEdges t).card = 0 := by
  rw [linkEdges, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨u,v⟩ he ⟨hu,hv⟩
  exact hn ⟨u,v,hu,hv,.inl (mem_drop.mp he).1⟩

theorem no_loss_triangles (he : E.Simple) (hn : ¬ E.Tri t) :
    E.triangles.card = (E.drop t).triangles.card := by
  rw [triangles_drop he t,no_link hn,add_zero]

private theorem second_shift (a : Fees κ σ W μ η)
    (hr : ProductRule (V ⊕ (V × V)) S) (hv : Valid E m μ)
    (ht : E.deg t = 3) (mt : m t = μ) (hn : ¬ E.Tri t)
    {x : S} (hx : 0 < μ x)
    (hu : HasRatio κ σ W μ η E m t 3 (conditional W μ x))
    (hb : HasRatio κ σ W μ η E m t 6 (marginal W μ)) :
    (∑ y, μ y * bound κ (E.drop t) (after E W μ m t y)) ≤ gain W μ x * bound κ E m := by
  have hp : 0 < E.deg t := by omega
  have hmax (v : V) : E.deg v ≤ E.deg t := by rw [ht]; exact hv.capped v
  have eq := adjusted_prod hv a.price a.single t
  rw [no_link hn,pow_zero,one_mul] at eq
  obtain ⟨i,hi,h₁⟩ := hu
  obtain ⟨j,hj,h₂⟩ := hb
  have ne : i ≠ j := by
    intro e
    subst j
    have hh := h₁.weight.symm.trans h₂.weight
    norm_num at hh
  simp_rw [← factors_prod κ (E.drop t)]
  rw [← eq]
  refine affinity_holder a.normal hr (f := fun k y => factors κ (E.drop t)
    (after E W μ m t y) k) ?_ (sum_weights hv.simple hp) hx hi hj ne h₁ h₂
  intro k hk
  cases k with
  | inl v =>
    have he := iso_estimate a.normal hv a.price a.single hp v
    rw [mt] at he
    exact he
  | inr e =>
    rcases e with ⟨u,v⟩
    have he := edge_estimate a.normal hv a.price a.single hmax (u := u) (v := v)
      (Or.inl (inr_mem_disjSum.mp hk))
    rw [mt] at he
    exact he

theorem Site.average (a : Fees κ σ W μ η) (hr : ProductRule (V ⊕ (V × V)) S)
    (hv : Valid E m μ) (s : Site E m μ w t) :
    (∑ x, μ x * ∑ y, μ y * bound κ ((E.drop w).drop t)
      (after (E.drop w) W μ (after E W μ m w x) t y)) ≤ rho W μ * bound κ E m := by
  have hn : ¬ (E.drop w).Tri t :=
    fun ht => (s.second t (.inl rfl)).2.2 (ht.mono (drop_sub _ _))
  rw [rho,sum_mul]
  apply sum_le_sum
  intro x _
  rcases (a.normal.mass x).eq_or_lt with hx | hx
  · rw [← hx,zero_mul,zero_mul,zero_mul]
  obtain ⟨ht,mt⟩ := s.center hv W x
  have hb := second_shift a hr (s.valid a.normal hv x) ht mt hn hx
    (s.common_ratio a hv hx) (s.outside_ratio a hv x)
  rw [first_shift a hv s.first hx] at hb
  exact (mul_le_mul_of_nonneg_left hb hx.le).trans_eq (by ring)

end Cubic.Stability
