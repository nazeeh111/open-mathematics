import Direct.SectionPriceAnchors
import Direct.SectionPriceCatalogue
import Direct.SectionDepthExpand

/-!
# Bounded switch lists after unknown exterior pins

The learner uses three fixed samples for the edge estimates, the exact
partition and recovery tests, and the exterior masks. The samples are
independent of the target and can be reused on every face.
-/

open Finset UniformBarrier Direct.Section.Splice Direct.Repetition.Prune Direct.Repetition.Cut
namespace Direct.Section.Price

def edgeTolerance (d b : ℕ) (τ : ℚ) : ℚ :=
  threshold b (τ / 2) / ((2 ^ d : ℕ) : ℚ)^2

def maskTolerance (d b ℓ : ℕ) (τ : ℚ) : ℚ :=
  cutoff b ℓ τ / (((2 * ℓ + b + 3 ^ d : ℕ) : ℚ)^2 + 1)

theorem edgeTolerance_pos (d b : ℕ) {τ : ℚ} (pos : 0 < τ) : 0 < edgeTolerance d b τ :=
  div_pos (threshold_pos _ (by positivity)) (by positivity)

theorem maskTolerance_pos (d b ℓ : ℕ) {τ : ℚ} (pos : 0 < τ) : 0 < maskTolerance d b ℓ τ :=
  div_pos (cutoff_pos _ _ pos) (by positivity)

theorem edge_precision (d b : ℕ) (τ : ℚ) :
    ((2 ^ d : ℕ) : ℚ)^2 * edgeTolerance d b τ ≤ threshold b (τ / 2) := by
  rw [edgeTolerance, ← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem mask_precision (d b ℓ : ℕ) (τ : ℚ) :
    (((2 * ℓ + b + 3 ^ d : ℕ) : ℚ)^2 + 1) * maskTolerance d b ℓ τ ≤ cutoff b ℓ τ := by
  rw [maskTolerance, ← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- Upper bound on the list size. Neither the depth nor the number of
ambient coordinates occurs in it. -/
def catalogueCap (b ℓ : ℕ) (τ : ℚ) : ℚ :=
  directCap b (τ / 2) / cutoff b ℓ τ

variable {I H J K : Type} [DecidableEq I]

def maskFace (z : Input (I ⊕ I)) : Face I := fun i =>
  if z (.inl i) then some (z (.inr i)) else none

theorem prune_mask (t : DT I) (z : Input (I ⊕ I)) :
    (prune t (maskFace z)).run = masked t.run z := by
  rw [run_prune]
  funext x
  apply congrArg t.run
  funext i
  cases flag : z (.inl i) <;> simp [write, maskFace, applyMask, flag]

variable [Fintype I] [Fintype H] [Fintype J] [Fintype K]

/-- Public data sufficient for every target of depth at most `d`. -/
structure Ready (V : H → Input I) (W : J → Input (I ⊕ I)) (M : K → Input (I ⊕ I))
    (order : List I) (d b ℓ : ℕ) (τ : ℚ) : Prop where
  positive : 0 < τ
  all : order.toFinset = univ
  universal : Universal W (6*d)
  edges : Direct.Fit.Regular V (edgeTolerance d b τ)
  masks : Direct.Fit.Regular M (maskTolerance d b ℓ τ)

variable [LinearOrder J] {V : H → Input I} {W : J → Input (I ⊕ I)} {M : K → Input (I ⊕ I)}
    {order : List I} {d b ℓ : ℕ} {τ : ℚ} {A B : Finset I} {w : Input I} {t : DT I}

def catalogue (V : H → Input I) (W : J → Input (I ⊕ I)) (M : K → Input (I ⊕ I))
    (order : List I) (b ℓ : ℕ) (τ : ℚ) (f : Event I) : Finset (Finset I) :=
  masked_list M (direct V W order b (τ / 2)) b ℓ τ f

theorem catalogue_size {f : Event I} (hit : B ∈ catalogue V W M order b ℓ τ f) :
    B.Nonempty ∧ B.card ≤ b :=
  masked_list_size (fun _ _ h => direct_size h) hit

theorem Ready.bound (ready : Ready V W M order d b ℓ τ)
    (up : Monotone t.run) (shallow : depth t ≤ d) :
    ((catalogue V W M order b ℓ τ t.run).card : ℚ) ≤ catalogueCap b ℓ τ := by
  letI : Nonempty K := ready.masks.nonempty
  apply masked_list_bound ready.positive
  intro j
  have monotone := masked_mono up (M j)
  rw [← prune_mask] at monotone ⊢
  exact direct_bound ready.universal ready.all ready.edges monotone
    ((Depth.prune_depth _ _).trans shallow) (half_pos ready.positive) (edge_precision d b τ)

theorem Ready.covers (ready : Ready V W M order d b ℓ τ)
    (up : Monotone t.run) (shallow : depth t ≤ d)
    (disj : Disjoint A B) (pins : A.card ≤ ℓ)
    (nonempty : B.Nonempty) (size : B.card ≤ b)
    (sw : Switch (fun y => t.run (splice A w y)) B)
    (used : ∀ i ∈ B, Essential (fun y => t.run (splice A w y)) i)
    (active : τ ≤ activity (fun y => t.run (splice A w y)) B) :
    B ∈ catalogue V W M order b ℓ τ t.run := by
  apply masked_list_mem ready.masks up shallow ready.positive (mask_precision d b ℓ τ)
    pins size disj sw used active
  intro z sw' used' active'
  rw [← prune_mask] at sw' used' active' ⊢
  exact direct_mem ready.universal ready.all ready.edges
    ((Depth.prune_depth _ _).trans shallow) (half_pos ready.positive) (edge_precision d b τ)
    nonempty size sw' used' active'

end Direct.Section.Price
