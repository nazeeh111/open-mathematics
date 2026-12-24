import Cubic.Account
import Cubic.Facts

/-! The induction bound after deleting the edges of a K₄ component. -/

noncomputable section

namespace Cubic

open Finset

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
variable {E : Edges V} {D : Finset V} {μ : S → ℝ} {m : V → S → ℝ} {κ : Price S}

namespace Normalization

omit [Fintype V] in
private lemma four_triangle (h : E.Four D) {u : V} (hu : u ∈ D) : E.Tri u := by
  have hc : 1 < (D.erase u).card := by rw [card_erase_of_mem hu, h.1]; decide
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp hc
  obtain ⟨hvu, hv⟩ := mem_erase.mp hv
  obtain ⟨hwu, hw⟩ := mem_erase.mp hw
  exact ⟨v, w, (h.2 u hu v).mpr ⟨hv, hvu.symm⟩, (h.2 u hu w).mpr ⟨hw, hwu.symm⟩,
    (h.2 v hv w).mpr ⟨hw, hvw⟩⟩

omit [Fintype V] in
private lemma outside_adj {u v : V} :
    (outside E D).Adj u v ↔ E.Adj u v ∧ u ∉ D ∧ v ∉ D := by
  simp only [Edges.Adj, outside, mem_filter]
  tauto

private lemma outside_degree (he : E.Simple) (h : E.Four D) (u : V) (hu : u ∉ D) :
    (outside E D).deg u = E.deg u := by
  have hsub : outside E D ⊆ E := filter_subset _ _
  apply Edges.deg_of_adj_iff (he.mono hsub) he
  intro v
  rw [outside_adj]
  exact ⟨And.left, fun hadj =>
    ⟨hadj, hu, fun hv => hu ((h.2 v hv u).mp hadj.symm).1⟩⟩

omit [Fintype V] [Fintype S] in
private lemma removed_fee (hv : Valid E m μ) (κ : Price S) (h : E.Four D)
    (e : V × V) (he : e ∈ E) (hdel : ¬ (e.1 ∉ D ∧ e.2 ∉ D)) :
    edgeFee κ E m e = κ μ μ 3 3 := by
  have hadj : E.Adj e.1 e.2 := Or.inl he
  have h₁ : e.1 ∈ D := by
    by_contra hn
    exact hdel ⟨hn, fun h₂ => hn ((h.2 e.2 h₂ e.1).mp hadj.symm).1⟩
  have h₂ := ((h.2 e.1 h₁ e.2).mp hadj).1
  obtain ⟨hd₁, hm₁⟩ := hv.tri _ (four_triangle h h₁)
  obtain ⟨hd₂, hm₂⟩ := hv.tri _ (four_triangle h h₂)
  rw [edgeFee, hd₁, hm₁, hd₂, hm₂]

omit [Fintype S] in
private lemma removed_count (hv : Valid E m μ) (h : E.Four D) :
    (E.filter fun e => ¬ (e.1 ∉ D ∧ e.2 ∉ D)).card = 6 := by
  let f : V → ℕ := fun v => if v ∈ D then 1 else 0
  have ends (e : V × V) (he : e ∈ E) :
      f e.1 + f e.2 = if ¬ (e.1 ∉ D ∧ e.2 ∉ D) then 2 else 0 := by
    have hadj : E.Adj e.1 e.2 := Or.inl he
    by_cases h₁ : e.1 ∈ D
    · have h₂ := ((h.2 e.1 h₁ e.2).mp hadj).1
      simp [f,h₁,h₂]
    · have h₂ : e.2 ∉ D := fun h₂ => h₁ ((h.2 e.2 h₂ e.1).mp hadj.symm).1
      simp [f,h₁,h₂]
  have vertices (v : V) (_ : v ∈ univ) : E.deg v • f v = if v ∈ D then 3 else 0 := by
    by_cases hd : v ∈ D
    · simp [f,hd,(hv.tri v (four_triangle h hd)).1]
    · simp [f,hd]
  have eq := Edges.sum_ends hv.simple f
  rw [sum_congr rfl ends, sum_congr rfl vertices, ← sum_filter, ← sum_filter] at eq
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, filter_univ_mem, h.1] at eq
  omega

private lemma four_bound (hv : Valid E m μ) (κ : Price S) (hμ : ∑ i, μ i = 1)
    (h : E.Four D) (hm : ∀ u ∈ D, m u = μ) :
    bound κ E m = κ μ μ 3 3 ^ 6 * bound κ (outside E D) m := by
  have hd := outside_degree hv.simple h
  have hi (v : V) (_ : v ∈ univ) : isoFee (outside E D) m v = isoFee E m v := by
    by_cases hv : v ∈ D
    · simp [isoFee, hm v hv, hμ]
    · simp [isoFee, hd v hv]
  have he (e : V × V) (he : e ∈ outside E D) :
      edgeFee κ (outside E D) m e = edgeFee κ E m e := by
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp he
    rw [edgeFee, edgeFee, hd _ h₁, hd _ h₂]
  have rem : (∏ e ∈ E.filter (fun e => ¬ (e.1 ∉ D ∧ e.2 ∉ D)), edgeFee κ E m e) =
      κ μ μ 3 3 ^ 6 := by
    rw [prod_congr rfl (fun e he => removed_fee hv κ h e (mem_filter.mp he).1
      (mem_filter.mp he).2), prod_const, removed_count hv h]
  unfold bound
  rw [prod_congr rfl hi, prod_congr rfl he, ← prod_filter_mul_prod_filter_not E
    (fun e => e.1 ∉ D ∧ e.2 ∉ D) (edgeFee κ E m), rem, outside]
  ac_rfl

end Normalization

/-- Each of the six removed edges of a K₄ component costs the full
degree-three price. All isolated vertex factors stay unchanged. -/
theorem four_step (hv : Valid E m μ) (κ : Price S) (hμ : ∑ i, μ i = 1)
    (h : E.Four D) :
    (outside E D).card < E.card ∧ Valid (outside E D) m μ ∧
    (∀ u ∈ D, m u = μ) ∧ bound κ E m = κ μ μ 3 3 ^ 6 * bound κ (outside E D) m := by
  have hsub : outside E D ⊆ E := filter_subset _ _
  have hm (u : V) (hu : u ∈ D) : m u = μ :=
    (hv.tri u (Normalization.four_triangle h hu)).2
  refine ⟨?_, ⟨hv.simple.mono hsub, fun v => (Edges.deg_mono hsub v).trans (hv.capped v),
    hv.nn, ?_⟩, hm, Normalization.four_bound hv κ hμ h hm⟩
  · refine card_lt_card ⟨hsub, ?_⟩
    intro hs
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < D.card by rw [h.1]; decide)
    obtain ⟨v, _, hadj, _⟩ := Normalization.four_triangle h hu
    exact (Normalization.outside_adj.mp (hadj.mono hs)).2.1 hu
  · intro u ht
    have hu : u ∉ D := by
      obtain ⟨v, _, hadj, _⟩ := ht
      exact (Normalization.outside_adj.mp hadj).2.1
    rw [Normalization.outside_degree hv.simple h u hu]
    exact hv.tri u (ht.mono hsub)

end Cubic
