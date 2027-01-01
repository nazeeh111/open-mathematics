import Direct.FitReady
import Direct.FitFieldExist

/-!
# A finite uniform guarantee without a hypothesis on the data

One list of centers works for every target of the prescribed size.
All calls use the explicit learner. The count is of table entries
per call. A new fit is run for each leaf of the previous tree.
-/

open Finset UniformBarrier
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

variable {I J : Type} [LinearOrder I] [Fintype I] [Fintype J]
  {s L u t : ℕ} {ε : ℚ} {W : J → Input I}

def Guarantee (s L u t : ℕ) (ε : ℚ) (W : J → Input I) (f : Input I → Bool) : Prop :=
  let r := passes u t
  let p := plan s L u t
  let o := program s L u t W f
  Fresh o blank ∧ depth o ≤ r*(L+u+12) ∧ o.leaves ≤ s^r ∧
  ((univ.filter fun x => f x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤ ε ∧
  (∑ j ∈ range r, (learn p W j f).leaves) ≤ r * s^r ∧
  ∀ F, entries p W (rest f F) ≤ bound (Fintype.card I) L u t * s

theorem uniform_fit (hs : 1 ≤ s) (hl : 2*(s:ℚ) ≤ 2^L) (hu : 2 ≤ ε * 2^u)
    (ht : 1 ≤ t) (tu : t ≤ u) (reg : Regular W (bias (plan s L u t)))
    (f : Input I → Bool) (tree : ∃ T : DT I, T.run = f ∧ T.leaves ≤ s) :
    Guarantee s L u t ε W f := by
  obtain ⟨T,rfl,size⟩ := tree
  exact program_spec hs hl hu ht tu reg T size

theorem field_fit {K : Type} [Field K] [Fintype K] {χ : K → Bool} (char : IsBitCharacter χ)
    {n : ℕ} (idx : I ↪ Fin n) (hs : 1 ≤ s) (hl : 2*(s:ℚ) ≤ 2^L) (hu : 2 ≤ ε * 2^u)
    (ht : 1 ≤ t) (tu : t ≤ u) (large : (n:ℚ) ≤ bias (plan s L u t) * Fintype.card K)
    (f : Input I → Bool) (tree : ∃ T : DT I, T.run = f ∧ T.leaves ≤ s) :
    Guarantee s L u t ε (fun a i => fieldSample n χ a (idx i)) f :=
  uniform_fit hs hl hu ht tu (char.regular_on idx large) f tree

/-- No target property beyond representability by a tree of the given
size is used. The conclusion is simultaneous in the target function. -/
theorem finite_fit (I : Type) [LinearOrder I] [Fintype I]
    (hs : 1 ≤ s) (hl : 2*(s:ℚ) ≤ 2^L) (hu : 2 ≤ ε * 2^u) (ht : 1 ≤ t) (tu : t ≤ u) :
    ∃ N : ℕ, 0 < N ∧ (N:ℚ) ≤ (2 * max 1 ((Fintype.card I:ℚ) / bias (plan s L u t)))^2 ∧
      ∃ centers : Fin N → Input I, ∀ f : Input I → Bool,
        (∃ T : DT I, T.run = f ∧ T.leaves ≤ s) → Guarantee s L u t ε centers f := by
  obtain ⟨N, pos, cap, centers, law⟩ :=
    exists_regular_sample I (bias_valid (plan_valid hs hl ht u)).1
  exact ⟨N, pos, cap, centers, uniform_fit hs hl hu ht tu law⟩

end Direct.Fit
