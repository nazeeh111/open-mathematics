import Direct.SweepMix

open Finset Direct.Address Direct.Sweep
open scoped Classical BigOperators
noncomputable section
namespace CheckSweep

variable {I : Type} {f : Finset I → Prop} {C P Q A H : Finset I} {W b L k : ℕ}

theorem prices (m : Monotone f) (p : Prime f P) (q : Prime f Q) (ne : P ≠ Q) :
    (∃ B ∈ blocks f P Q, B.Nonempty ∧ B.card ≤ 2 * (B ∩ C).card) ∨
    Path f C ((P ∩ C) ∩ (Q ∩ C)) ((P ∩ C) ∪ (Q ∩ C)) (P ∩ C) (Q ∩ C) :=
  sweep m p q ne

theorem sparse (p : Prime f P) (i : I) (t : ℕ) :
    ((menu f P Q i).filter fun X => X.card = t).card ≤ 4 :=
  at_most_four p Q i t

theorem lift (h : EitherAt f C W b L) (a : A ⊆ C) (z : H ⊆ A) :
    EitherAt (fun X => f (H ∪ (X \ A))) (C \ A) W b L :=
  passes h a z

theorem small_case [Fintype I] (m : Monotone f) (h : EitherAt f C W b L)
    (p : Prime f P) (t : P.Nonempty) (q : I → Finset I) (T : Finset I)
    (n : T.card = 2*W+1) (a : ∀ i ∈ T, Prime f (q i) ∧ i ∈ q i) :
    (C \ (P ∪ moves f P b)).card ≤ L ∨ W <
    (T.filter fun i => ready f C P (q i) i).card :=
  enough m h p t q n a

theorem choices (B : Finset I) (a : B.Nonempty) (d : B.card ≤ 2*(B ∩ C).card) :
    ∃ D : Finset I, D ⊆ B ∧ D ⊆ C ∧ 0 < D.card ∧ D.card = (B.card+1)/2 :=
  use_block B ⟨a,d⟩

theorem has_steps [Fintype I] (h : ∀ P, Prime f P → 2*W < (moves f P b).card) :
    Nonempty (Routes f W b) := make_routes h

theorem walk [Fintype I] (a : Routes f W b) (p : Prime f P)
    (cap : ∀ R ⊆ C, (active f C R).card ≤ W) (n : C.card ≤ k) :
    (2*W+1)^(4*k) * k ≤ 2 * (∑ i ∈ C, score a {i} (4*k) P) ∧
    (∑ i : I, score a {i} (4*k) P) ≤ (2*W+1)^(4*k) * (4*k*b) :=
  total_votes a p cap n

theorem conserve (n : C.card ≤ k) (mass : ℕ) (pos : 0 < mass)
    (got : Finset I → ℕ) (sent : Finset I → Finset I → ℕ) (endAt : Finset I → Prop)
    (add : ∀ Y ⊆ C, (if Y = ∅ then mass else 0) +
      ∑ X ∈ C.powerset, sent X Y ≤ got Y)
    (continueAt : ∀ X ⊆ C, mass ≤ 2^(k+1) * got X → ¬endAt X →
      got X ≤ ∑ Y ∈ C.powerset, sent X Y) :
    ∃ X ⊆ C, mass ≤ 2^(k+1) * got X ∧ endAt X :=
  flow_on_subsets C k mass n pos got sent endAt add continueAt

end CheckSweep

#print axioms CheckSweep.prices
#print axioms CheckSweep.sparse
#print axioms CheckSweep.lift
#print axioms CheckSweep.small_case
#print axioms CheckSweep.choices
#print axioms CheckSweep.has_steps
#print axioms CheckSweep.walk
#print axioms CheckSweep.conserve
