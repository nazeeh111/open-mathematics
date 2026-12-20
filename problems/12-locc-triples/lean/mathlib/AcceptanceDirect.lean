import ExactQuquart
import MeasurementControls
import Lean.Util.CollectAxioms

open Matrix
namespace LOCC

/-- Every allowed input, in coefficient coordinates, with prescribed sender. -/
theorem ququart_discrimination
    (X : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (maxEntangled : ∀ i, (X i)ᴴ * X i = (1/4:ℂ) • (1:Matrix (Fin 4) (Fin 4) ℂ))
    (orthogonal : ∀ i j, i ≠ j → trace ((X i)ᴴ * X j) = 0) :
    QuquartTree.measured X ∧ QuquartTree.measured (fun i => (X i)ᵀ) :=
  QuquartTree.prescribed_to_states Six.both_initiators X maxEntangled orthogonal

open QuquartTree

/-- Operational form. Each amplitude ψ i a b has label i, Alice index a
and Bob index b. No unitary matrices or protocol data enter the premises. -/
theorem amplitudes_discriminated
    (ψ : Fin 3 → Fin 4 → Fin 4 → ℂ)
    (mixed : ∀ i a c, ∑ b, ψ i a b * star (ψ i c b) =
      if a = c then (1/4:ℂ) else 0)
    (orthogonal : ∀ i j, i ≠ j → ∑ a, ∑ b, star (ψ i a b) * ψ j a b = 0) :
    (∀ i, ∑ a, ∑ b, Complex.normSq (ψ i a b) = 1) ∧
    measured (asMatrices ψ) ∧ measured (asMatrices (exchanged ψ)) := by
  rw [asMatrices_exchanged]
  exact ⟨amplitude_norm ψ mixed,
    ququart_discrimination _ (marginal_matrix ψ mixed) (amplitudes_orthogonal ψ orthogonal)⟩

theorem bell_protocols :
    measured (asMatrices cyclicBell) ∧ measured (asMatrices (exchanged cyclicBell)) :=
  (amplitudes_discriminated cyclicBell cyclicBell_mixed cyclicBell_orthogonal).2

theorem duplicate_impossible (X : Input) (same : X 0 = X 1) : ¬ measured X := by
  intro h
  exact (show (0 : Label) ≠ 1 by decide) (measured_injective h same)

example : QuquartTree.UniversalExactTree := Six.ququart_LOCC

#print axioms amplitudes_discriminated
#print axioms ququart_discrimination
#print axioms bell_protocols
#print axioms duplicate_impossible
#print axioms Six.ququart_LOCC

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``amplitudes_discriminated, ``ququart_discrimination,
      ``Six.both_initiators, ``Six.ququart_LOCC, ``bell_protocols, ``duplicate_impossible] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end LOCC
