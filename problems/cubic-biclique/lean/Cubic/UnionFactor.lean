import Cubic.Account
import Cubic.NormPart

/-!
# Factoring a complete bipartite component

Conditioning on a vertex in one class multiplies every measure in the other
class by the same row of H. This is exactly the recursion for `bic`. Vertices
whose spins have been summed out remain isolated and carry a measure of
mass one, so the vertex type never changes.
-/

noncomputable section
namespace Cubic.Stability.UnionProof

open Finset Edges

variable {V S : Type*} [DecidableEq V] {E : Edges V} {A B : Finset V} {u : V}

/-- The two sides have each other as their full neighbourhoods. Either side
may be empty after removing some of the vertices. -/
structure Block (E : Edges V) (A B : Finset V) : Prop where
  disj : Disjoint A B
  left : ∀ a ∈ A, ∀ b, E.Adj a b ↔ b ∈ B
  right : ∀ b ∈ B, ∀ a, E.Adj b a ↔ a ∈ A

omit [DecidableEq V] in
private lemma Block.swap (h : Block E A B) : Block E B A :=
  ⟨h.disj.symm, h.right, h.left⟩

private lemma Block.drop (h : Block E A B) (hu : u ∈ A) :
    Block (E.drop u) (A.erase u) B := by
  refine ⟨Disjoint.mono_left (erase_subset _ _) h.disj, ?_, ?_⟩
  · intro a ha b
    obtain ⟨hne, ha⟩ := mem_erase.mp ha
    rw [adj_drop, h.left a ha b]
    exact ⟨And.left, fun hb =>
      ⟨hb, hne, fun e => disjoint_left.mp h.disj hu (e ▸ hb)⟩⟩
  · intro b hb a
    have hne : b ≠ u := fun e => disjoint_left.mp h.disj hu (e ▸ hb)
    rw [adj_drop, h.right b hb a, mem_erase]
    exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hne, h.1⟩⟩

private lemma drop_outside (E : Edges V) (hu : u ∈ A) (B : Finset V) :
    outside (E.drop u) (A.erase u ∪ B) = outside E (A ∪ B) := by
  ext e
  by_cases h₁ : e.1 = u
  · simp [outside, h₁, hu]
  by_cases h₂ : e.2 = u
  · simp [outside, h₂, hu]
  simp [outside, h₁, h₂]

private lemma restore (h : Block E A B) (hu : u ∈ A) (H : Matrix S S ℝ)
    (ν : S → ℝ) (m : V → S → ℝ) (x : S) :
    (fun v => if v ∈ A.erase u ∪ B then ν else after E H ν m u x v) =
      (fun v => if v ∈ A ∪ B then ν else m v) := by
  funext v
  by_cases he : v = u
  · subst v
    simp [after, hu]
  by_cases hb : v ∈ B <;> simp [after, he, h.left u hu, hb]

variable [Fintype V] [Fintype S] {H : Matrix S S ℝ} {ν : S → ℝ}

/-- The common measures on A and B can be arbitrary finite real weights. -/
def Factors (E : Edges V) (H : Matrix S S ℝ) (ν : S → ℝ) (A B : Finset V) : Prop :=
  ∀ (m : V → S → ℝ) (p q : S → ℝ), (∀ a ∈ A, m a = p) → (∀ b ∈ B, m b = q) →
    part E H m = bic H p q A.card B.card *
      part (outside E (A ∪ B)) H (fun v => if v ∈ A ∪ B then ν else m v)

private lemma Factors.swap (hs : ∀ i j, H i j = H j i) (hf : Factors E H ν B A) :
    Factors E H ν A B := by
  intro m p q ha hb
  rw [hf m q p hb ha, bic_swap hs q p, union_comm B A]

private lemma factor_step (he : E.Simple) (hs : ∀ i j, H i j = H j i) (hν : ∑ i, ν i = 1)
    (h : Block E A B) (hu : u ∈ A) (hf : Factors (E.drop u) H ν (A.erase u) B) :
    Factors E H ν A B := by
  intro m p q ha hb
  rw [part_drop he hs hν m u, ← card_erase_add_one hu, bic_succ_left, sum_mul]
  apply sum_congr rfl
  intro x _
  have hA : ∀ a ∈ A.erase u, after E H ν m u x a = p := by
    intro a h'
    obtain ⟨hne, h'⟩ := mem_erase.mp h'
    rw [after, if_neg hne, if_neg ((h.left u hu a).not.mpr (disjoint_left.mp h.disj h')),
      ha a h']
  have hB : ∀ b ∈ B, after E H ν m u x b = tilt H q x := by
    intro b h'
    have hne : b ≠ u := fun e => disjoint_left.mp h.disj hu (e ▸ h')
    rw [after, if_neg hne, if_pos ((h.left u hu b).mpr h'), hb b h']
  rw [hf _ p (tilt H q x) hA hB, drop_outside E hu, restore h hu, ha u hu, mul_assoc]

lemma factor_block (he : E.Simple) (hs : ∀ i j, H i j = H j i)
    (hν : ∑ i, ν i = 1) (h : Block E A B) : Factors E H ν A B := by
  induction hn : A.card + B.card using Nat.strong_induction_on generalizing E A B with
  | h n ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨u,hu⟩ := ha
      have lt : (A.erase u).card + B.card < n := by
        have := card_erase_add_one hu
        omega
      exact factor_step he hs hν h hu (ih _ lt (he.drop u) (h.drop hu) rfl)
    by_cases hb : B.Nonempty
    · obtain ⟨u,hu⟩ := hb
      have lt : (B.erase u).card + A.card < n := by
        have := card_erase_add_one hu
        omega
      exact Factors.swap hs (factor_step he hs hν h.swap hu
        (ih _ lt (he.drop u) (h.swap.drop hu) rfl))
    have ea := not_nonempty_iff_eq_empty.mp ha
    have eb := not_nonempty_iff_eq_empty.mp hb
    subst A
    subst B
    intro m p q _ _
    simp [bic_zero_left, outside]

end Cubic.Stability.UnionProof
