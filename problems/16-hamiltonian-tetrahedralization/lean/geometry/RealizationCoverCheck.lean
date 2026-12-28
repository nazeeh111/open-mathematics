import RealizationCover

namespace RealizationCoverCheck
open RealizationCover Finset

-- A specialization with arbitrary finite index and alphabet.
theorem checkCover {I A K : Type} [Fintype I] [Fintype A] [Fintype K]
    [DecidableEq I] [Nonempty A] (C : K → Finset (I → A)) (n : ℕ)
    (hn : 2*n ≤ Fintype.card I + 1)
    (hlocal : ∀ k, Restricted univ (C k)) (h : ∀ f, ∃ k, f ∈ C k) :
    Fintype.card A ^ n ≤ Fintype.card K * (Fintype.card A - 1) ^ n :=
  cover_bound C n hn hlocal h

abbrev Word := Fin 2 → Fin 2

def exampleCover (k : Fin 2) : Finset Word :=
  univ.filter fun w => w 0 + w 1 = k

example : ∀ k, Restricted univ (exampleCover k) := by
  unfold Restricted
  decide +kernel

example : ∀ w, ∃ k, w ∈ exampleCover k := by
  intro w
  exact ⟨w 0 + w 1, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

example : ¬Restricted univ (univ : Finset Word) := by
  unfold Restricted
  decide +kernel

-- The odd-dimensional gain already matters at one letter.
example : 2 ^ 1 ≤ Fintype.card (Fin 2) * (2 - 1) ^ 1 := by
  let single (i : Fin 2) : Finset (Fin 1 → Fin 2) := {fun _ => i}
  have h₁ : ∀ i, Restricted univ (single i) := by
    unfold single Restricted
    decide +kernel
  have h₂ : ∀ w, ∃ i, w ∈ single i := by
    intro w
    refine ⟨w 0, mem_singleton.mpr ?_⟩
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
  simpa only [Fintype.card_fin] using checkCover single 1 (by decide) h₁ h₂

#print axioms checkCover
#print axioms RealizationCover.slice_bound

end RealizationCoverCheck
