import Direct.ProbeInsertion

/-! A decision to stop or to query a nonempty set may depend on the
previous answers. The class description below makes no support known
to the plan. It imposes a common size bound on the unknown supports. -/

open Finset Direct.Erasure Direct.Probe UniformBarrier
open scoped Classical
noncomputable section
namespace CheckErasure

variable {U : Type} [Fintype U] [DecidableEq U] {q : ℕ}

def InClass (f : Finset U → Bool) (q : ℕ) : Prop :=
  ∃ S : Finset U, S.card ≤ q ∧ ∀ X Y : Finset U,
    (∀ i ∈ S, i ∈ X ↔ i ∈ Y) → f X = f Y

def Correct (p : Plan (Question U)) (q : ℕ) : Prop :=
  ∀ f : Finset U → Bool, InClass f q → p.run (fun X => f X.val) = f ∅

theorem exact_cost (room : q < Fintype.card U) :
    (∃ p : Plan (Question U), p.cost ≤ 2*q+1 ∧ Correct p q) ∧
      ∀ p : Plan (Question U), Correct p q → 2*q+1 ≤ p.cost := by
  haveI : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p,cap,works⟩ := optimum room
  exact ⟨⟨p,cap.le,works⟩,fun t ok => lower t ok⟩

theorem boundary (length : Fintype.card U = q+1)
    (L : Finset (Question U))
    (ok : ∀ f g : Finset U → Bool, InClass f q → InClass g q →
      (∀ X ∈ L, f X.val = g X.val) → f ∅ = g ∅) :
    (∀ i : U, (⟨{i},singleton_nonempty _⟩ : Question U) ∈ L) ∧
    ∀ i j : U, i ≠ j → (⟨{i,j},insert_nonempty _ _⟩ : Question U) ∈ L := by
  exact ⟨fixed_singles length L ok,fixed_pairs length L ok⟩

theorem small_error {I Z : Type} [Fintype Z] {d s r h : ℕ}
    (f : Graph h → Input I → Bool) (S : Input I → Finset (Edge h))
    (loc : ∀ x (G H : Graph h), (∀ e ∈ S x, G e = H e) → f G x = f H x)
    (budget : ∀ x, (S x).card ≤ q)
    (yes : ∀ G, (∃ w : Fin h → Fin h, ∀ i j, i < j → G ((i,w i),(j,w j)) = true) →
      ∃ t : UniformBarrier.Tree I, height t ≤ d ∧ t.leaves ≤ s ∧ t.run = f G)
    (G : Graph h) (draw : Z → Input I) (pos : 0 < r) :
    ∃ t : UniformBarrier.Tree I, height t ≤ (2*r-1)*d ∧ t.leaves ≤ s^(2*r-1) ∧
      (h*h)^r*(univ.filter fun z => t.run (draw z) ≠ f G (draw z)).card ≤
        q^r*Fintype.card Z := by
  exact approximate loc budget yes G draw pos

#print axioms exact_cost
#print axioms boundary
#print axioms small_error

end CheckErasure
