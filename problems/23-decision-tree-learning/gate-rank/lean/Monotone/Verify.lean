import Monotone.Shrink

/-! Correctness of capped verification and the number of example updates.
A builder that returns increasing hypotheses consistent with the example
set is a parameter. We do not enumerate gate witnesses here. -/
namespace CubeTree.Tree
open Finset

variable {I : Type} [DecidableEq I] [Fintype I]

def Fits (f g : (I → Bool) → Bool) (S : Finset (I → Bool)) : Prop :=
  ∀ x ∈ S, f x = g x

/-- What is checked by label and neighbor probes at a candidate prime. -/
def Pass (f g : (I → Bool) → Bool) (x : I → Bool) :=
  f x = g x ∧ MinimalOn f (g x) (univ : Finset I).toList x

/-- The verifier has either exhausted the list or seen more than the budget. -/
def Capped (g : (I → Bool) → Bool) (L : Finset (I → Bool)) (s : ℕ) : Prop :=
  (∀ x ∈ L, Extreme g x) ∧ ((∀ x, Extreme g x → x ∈ L) ∨ s < L.card)

variable {f g : (I → Bool) → Bool} {s : ℕ} {t : Tree I}
  {L S : Finset (I → Bool)}

lemma exact_of_extreme (ig : Up g) (iffn : Up f)
    (h : ∀ x, Extreme g x → f x = g x) : f = g := by
  funext x
  by_contra ng
  obtain ⟨ext,neq⟩ := counterexample ig iffn (univ : Finset I).toList
    (by simp) (Ne.symm ng)
  exact neq (h _ ext).symm

theorem verified (ifn : Up f) (ig : Up g) (ok : ∀ x, t.eval x = f x)
    (size : t.leaves ≤ s) (list : Capped g L s)
    (pass : ∀ x ∈ L, Pass f g x) : f = g := by
  have count : L.card ≤ t.leaves := by
    refine t.count ok L ?_
    intro x hx
    obtain ⟨e,check⟩ := pass x hx
    exact (extremes_iff ifn _ (by simp) e).mpr check
  rcases list.2 with all|over
  · exact exact_of_extreme ig ifn fun x ext => (pass x (all x ext)).1
  · omega

theorem failed {x : I → Bool} (ig : Up g) (list : Capped g L s) (mem : x ∈ L)
    (wrong : ¬Pass f g x) :
    f x ≠ g x ∨ ∃ i, x i = g x ∧ f (drop (g x) i x) ≠ g (drop (g x) i x) := by
  by_cases eq : f x = g x
  · right
    have ext := (extremes_iff ig (univ : Finset I).toList (by simp) (x:=x) rfl).mp
      (list.1 x mem)
    apply Classical.byContradiction
    intro no
    apply wrong
    refine ⟨eq,?_⟩
    intro i hi hold same
    exact no ⟨i,hold,fun he => ext i hi hold (he.symm.trans same)⟩
  · exact .inl eq

/-- The next example is new, and the budget is not yet exhausted. -/
theorem progress (ifn : Up f) (ig : Up g) (ok : ∀ x, t.eval x = f x)
    (size : t.leaves ≤ s) (valid : ∀ x ∈ S, Extreme f x)
    (prior : Fits f g S) {x : I → Bool} (wrong : f x ≠ g x) :
    let y := shrink f (f x) (univ : Finset I).toList x
    Extreme f y ∧ f y ≠ g y ∧ y ∉ S ∧ S.card < s := by
  classical
  obtain ⟨ext,neq⟩ := counterexample ifn ig (univ : Finset I).toList (by simp) wrong
  let y := shrink f (f x) (univ : Finset I).toList x
  have fresh : y ∉ S := fun h => neq (prior y h)
  refine ⟨ext,neq,fresh,?_⟩
  have bound : (insert y S).card ≤ t.leaves := by
    refine t.count ok _ ?_
    intro z hz
    rcases mem_insert.mp hz with e|e
    · exact e.symm ▸ ext
    · exact valid z e
  rw [card_insert_of_not_mem fresh] at bound
  omega

end CubeTree.Tree
