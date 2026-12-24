import Cubic.SpecPairCount

/-!
The same product decomposition applies before and after the two tilts.
Only the two measures and degrees on the residual pairs change.
-/

noncomputable section
namespace Cubic.PairStep

open Finset Edges

variable {V S : Type*} [DecidableEq V]

/-- Price of the edges meeting the two residual pairs, with k edges between them. -/
noncomputable def localPrice (κ : Price S) (μ p q : S → ℝ) (d k : ℕ) : ℝ :=
  κ p p d d * κ q q d d * κ p q d d ^ k * κ p μ d 3 ^ (2-k) * κ q μ d 3 ^ (2-k)

/-- Edges are counted in F. Their degrees are measured in G, which may still
include the two vertices deleted from F. -/
structure Profile (F G : Edges V) (L R : Finset V) (m : V → S → ℝ)
    (μ p q : S → ℝ) (d : ℕ) : Prop where
  left : ∀ v ∈ L, G.deg v = d ∧ m v = p
  right : ∀ v ∈ R, G.deg v = d ∧ m v = q
  outer : ∀ u ∈ L ∪ R, ∀ v ∉ L ∪ R, F.Adj u v → G.deg v = 3 ∧ m v = μ

variable {F G : Edges V} {L R : Finset V} {m : V → S → ℝ}
    {μ p q : S → ℝ} {d : ℕ} {κ : Price S}

private lemma price_at {u v : V} {a b : ℕ} {r s : S → ℝ}
    (hu : G.deg u = a ∧ m u = r) (hv : G.deg v = b ∧ m v = s) :
    edgeFee κ G m (u,v) = κ r s a b := by
  simp only [edgeFee, hu.1, hu.2, hv.1, hv.2]

private lemma split_fee (hp : Prices κ μ) (hc : Counts F L R)
    (h : Profile F G L R m μ p q d) (e : V × V) (he : e ∈ F) :
    edgeFee κ G m e =
      (if e.1 ∉ L ∪ R ∧ e.2 ∉ L ∪ R then edgeFee κ G m e else 1) *
      ((if internal L e then κ p p d d else 1) *
       (if internal R e then κ q q d d else 1) *
       (if crossing L R e then κ p q d d else 1) *
       (if external L R e then κ p μ d 3 else 1) *
       (if external R L e then κ q μ d 3 else 1)) := by
  rcases e with ⟨u,v⟩
  have ha : F.Adj u v := Or.inl he
  rcases side_cases hc.disj u with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rcases side_cases hc.disj v with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
      simp [internal, crossing, external, h₁, h₂, h₃, h₄]
  · exact price_at (h.left u h₁) (h.left v h₃)
  · exact price_at (h.left u h₁) (h.right v h₄)
  · exact price_at (h.left u h₁)
      (h.outer u (mem_union_left _ h₁) v (by simp [h₃,h₄]) ha)
  · rw [price_at (h.right u h₂) (h.left v h₃), hp.symm]
  · exact price_at (h.right u h₂) (h.right v h₄)
  · exact price_at (h.right u h₂)
      (h.outer u (mem_union_right _ h₂) v (by simp [h₃,h₄]) ha)
  · rw [price_at (h.outer v (mem_union_left _ h₃) u (by simp [h₁,h₂]) ha.symm)
      (h.left v h₃), hp.symm]
  · rw [price_at (h.outer v (mem_union_right _ h₄) u (by simp [h₁,h₂]) ha.symm)
      (h.right v h₄), hp.symm]

lemma split_product (hp : Prices κ μ) (hc : Counts F L R)
    (h : Profile F G L R m μ p q d) :
    (∏ e ∈ F, edgeFee κ G m e) =
      (∏ e ∈ outside F (L ∪ R), edgeFee κ G m e) *
        localPrice κ μ p q d (crossCount F L R) := by
  rw [prod_congr rfl (split_fee hp hc h)]
  simp only [prod_mul_distrib, ← prod_filter, prod_const, hc.left, hc.right,
    hc.from_left, hc.from_right, pow_one]
  rfl

lemma price_power (κ : Price S) (μ : S → ℝ) {k : ℕ} (hk : k ≤ 2) :
    κ μ μ 3 3 ^ 5 * localPrice κ μ μ μ 3 k = κ μ μ 3 3 ^ (11 - k) := by
  rw [localPrice, ← pow_two, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

end Cubic.PairStep
