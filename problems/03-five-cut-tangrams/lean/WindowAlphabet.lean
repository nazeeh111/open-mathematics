import Refinement

namespace Tangrams.WindowAlphabet

variable {α : Type} {code : α → Nat → Nat} {next : Nat → Bool}

def codeFin (code : α → Nat → Nat) (bounded : ∀ a i, code a i < 5)
    (a : α) (i : Nat) : Fin 5 :=
  ⟨code a i, bounded a i⟩

theorem readWindow_codeFin_val (bounded : ∀ a i, code a i < 5) (a b : α) (phase i : Nat) :
    (Upper.ReadWindow (codeFin code bounded) a b phase i).val =
      Upper.ReadWindow code a b phase i := by
  unfold Upper.ReadWindow
  split <;> rfl

theorem anchorFin (bounded : ∀ a i, code a i < 5) (anchor : Upper.Anchored code next) :
    Upper.Anchored (codeFin code bounded) next := by
  intro a b c d hab hcd phase phase' hp hp' equal
  apply anchor a b c d hab hcd phase phase' hp hp'
  intro i hi
  simpa only [readWindow_codeFin_val] using congrArg Fin.val (equal i hi)

theorem localFin (bounded : ∀ a i, code a i < 5)
    (localAvoidance : Upper.LocalAvoidance code) :
    Upper.LocalAvoidance (codeFin code bounded) := by
  intro a b hab phase length hp positive short pair
  apply localAvoidance a b hab phase length hp positive short
  obtain ⟨tiles, count, coverage, conditions⟩ := pair
  refine ⟨tiles, count, coverage, ?_⟩
  intro tile ht
  obtain ⟨size, order, inside, same⟩ := conditions tile ht
  refine ⟨size, order, inside, ?_⟩
  intro i hi
  simpa only [readWindow_codeFin_val] using congrArg Fin.val (same i hi)

theorem exists_infinite_avoider
    (bounded : ∀ a i, code a i < 5)
    (anchor : Upper.Anchored code next)
    (localAvoidance : Upper.LocalAvoidance code)
    (sourceExists : ∃ source : Nat → α, Upper.SourceDistance source) :
    ∃ w : Nat → Fin 5, InfiniteAvoids w 5 := by
  obtain ⟨source, hs⟩ := sourceExists
  exact ⟨_, infinite_block_word_avoids_cut (anchorFin bounded anchor)
    (localFin bounded localAvoidance) hs⟩

#print axioms exists_infinite_avoider
end Tangrams.WindowAlphabet
