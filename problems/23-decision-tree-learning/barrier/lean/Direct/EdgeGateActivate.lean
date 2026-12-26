import Direct.EdgeGatePrice

/-! Fresh forced neighbors bound costly one answers. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000


set_option exponentiation.threshold 1024
variable {I : Type} [DecidableEq I] {S Z O A : Finset I}

/-- The current compulsory vertices are the initial singletons and
the neighbors of positive answers already given. -/
def forced (N : I → Finset I) (A R : Finset I) := A ∪ R.biUnion N

/-- R records previous one answers. The condition on a new one
says there is still a live edge at its vertex. -/
inductive Ones (N : I → Finset I) (A : Finset I) : Finset I → Prop
  | start : Ones N A ∅
  | add {R i j} (t : Ones N A R) (adj : j ∈ N i)
      (new : j ∉ forced N A R) : Ones N A (insert i R)

variable {N : I → Finset I}

theorem forced_grows (N : I → Finset I) (A R : Finset I) (i : I) :
    forced N A R ⊆ forced N A (insert i R) := by
  apply union_subset_union (Subset.refl _)
  exact biUnion_subset.mpr fun j h x hx =>
    mem_biUnion.mpr ⟨j,mem_insert_of_mem h,hx⟩

theorem Ones.increase (t : Ones N A O) :
    O.card + A.card ≤ (forced N A O).card := by
  induction t with
  | start => simp [forced]
  | @add R i j _ adj fresh ih =>
    have h : insert j (forced N A R) ⊆ forced N A (insert i R) := by
      apply insert_subset_iff.mpr
      exact ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,mem_insert_self ..,adj⟩),
        forced_grows ..⟩
    have a := card_le_card h
    rw [card_insert_of_not_mem fresh] at a
    have b := card_insert_le i R
    omega

theorem Ones.finish (t : Ones N A O)
    (complete : forced N A O ⊆ Z ∪ S) : O.card + A.card ≤ Z.card + S.card :=
  t.increase.trans ((card_le_card complete).trans (card_union_le Z S))

/-- All strong requests have been put in S, even strong ones.
Z and O count weak zero and weak one requests respectively. -/
theorem Ones.receipt (t : Ones N A O)
    (complete : forced N A O ⊆ Z ∪ S) {k B e : ℕ}
    (demand : e ≤ k+S.card+2*(Z.card+O.card)+A.card)
    (prices : 2^(k+140*S.card) ≤ B^512) :
    charged e B S.card Z.card :=
  weak_charge (t.finish complete) demand prices

end Direct.GraphGate
