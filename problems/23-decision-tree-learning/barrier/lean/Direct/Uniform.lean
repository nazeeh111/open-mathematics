import Direct.Dialogue
import Direct.Grid
import Mathlib.FieldTheory.Finite.GaloisField

/-! From arbitrary three-literal clauses to checked search. All estimates
of probabilities and cardinalities are on finite sets. This theorem
does not formalize a model of computation or a SAT time conjecture. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section
namespace Direct
open Numeric Coding

set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1600000

variable {m r v b a : ℕ} {s : Parameters}

/-- The input code is additive on binary messages, so testing guesses
on projected coordinates reduces to linear equations. -/
theorem make_code (scale : Scale m r s v b a) :
    ∃ E : s.Vectors m, (∀ x y i, E (x+y) i = E x i + E y i) ∧
      Parameters.Correctable E := by
  let F := GaloisField 2 b
  letI : Fintype F := Fintype.ofFinite F
  have hb := scale.field
  have order : Fintype.card F = 2^b := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 b (by omega)
  have rank : Module.finrank Bit F = b := GaloisField.finrank 2 (by omega)
  let e : F ≃+ Word b := (Module.finBasisOfFinrankEq Bit F rank).equivFun.toAddEquiv
  let side := 2^(b-7)
  have exact_side : 128*side = Fintype.card F := by
    rw [order,show (128:ℕ) = 2^7 by decide]
    unfold side
    rw [← pow_add,Nat.add_sub_of_le hb]
  have pos : 0 < side := Nat.pow_pos (by decide)
  obtain ⟨node⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin side) ≤ Fintype.card F by rw [Fintype.card_fin]; omega)
  have room : 2 * (32*side+1) ≤ Fintype.card F := by omega
  have order' : Fintype.card F = s.H := order.trans scale.order.symm
  apply correctable_of_outer (Grid.outer node e room) scale.rate
  · simp only [Grid.Cells,Fintype.card_fun,Fintype.card_fin]
    rw [mul_comm]
    exact scale.capacity
  · rw [Fintype.card_fun,Fintype.card_fin,order',mul_comm]
    exact scale.length
  · exact scale.radius
  rw [order']
  exact scale.support

/-- All large message lengths, every output exponent and every formula
with duplicate clauses removed. The same code, dimensions and sampling
scheme are fixed before choosing the formula or the learner. The
numerical constant is absolute, independent of the output exponent.
The quantified program need only be accurate on balanced n-leaf
targets. The output may use the larger cap in leafExponent. -/
theorem uniform_search (r : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ (s : Parameters) (v b a : ℕ) (E : s.Vectors m),
        Scale m r s v b a ∧
        (∀ x y i, E (x+y) i = E x i + E y i) ∧ Parameters.Correctable E ∧
        ∀ c ≤ (2*m)^3, ∀ cs : Fin c → Clause (Fin m), Parameters.Works E cs (leafExponent r s.n) v b := by
  refine ⟨cutoff r,?_⟩
  intro m big
  obtain ⟨s,v,b,a,scale⟩ := calibrate big
  obtain ⟨E,linear,code⟩ := make_code scale
  exact ⟨s,v,b,a,E,scale,linear,code,fun _ few cs => Parameters.following scale code few cs⟩

/-- The implication for adaptive membership queries, with no syntactic
validity or resource assumption on the behavior outside the successful
event. The finite dialogue can be unfolded separately for every fixed
tape of a time-bounded randomized machine. -/
theorem uniform_interactive (r : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ (s : Parameters) (v b a : ℕ) (E : s.Vectors m),
        Scale m r s v b a ∧
        (∀ x y i, E (x+y) i = E x i + E y i) ∧ Parameters.Correctable E ∧
        ∀ c ≤ (2*m)^3, ∀ cs : Fin c → Clause (Fin m),
          Parameters.Interactive E cs (leafExponent r s.n) v b := by
  obtain ⟨m₀,all⟩ := uniform_search r
  refine ⟨m₀,?_⟩
  intro m large
  obtain ⟨s,v,b,a,E,scale,linear,repair,works⟩ := all m large
  have pos : 0 < s.n := by
    obtain ⟨d,eq⟩ := scale.dimension
    rw [eq]; exact Nat.pow_pos (by decide)
  exact ⟨s,v,b,a,E,scale,linear,repair,
    fun c few cs => Parameters.interactive_of_works (works c few cs) pos⟩

end Direct
