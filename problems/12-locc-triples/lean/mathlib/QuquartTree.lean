import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Star
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Topology.Compactness.Compact

open Matrix
open scoped BigOperators

namespace LOCC.QuquartTree

abbrev Label := Fin 3
abbrev First := Fin 4
abbrev Binary := Fin 2
abbrev Gate := Matrix (Fin 4) (Fin 4) ℂ
abbrev Input := Label → Gate

inductive Slot where
  | a₀ : First → Slot
  | b₁ : First → Binary → Slot
  | a₂ : First → Binary → Binary → Slot
  | b₃ : First → Binary → Binary → Label → Slot

abbrev Protocol := Slot → Gate

def instrument {N : Type*} [Fintype N] (K : N → Gate) : Prop :=
  ∑ i, (K i)ᴴ * K i = 1

def complete (K : Protocol) : Prop :=
  instrument (fun a => K (.a₀ a)) ∧
  (∀ a, instrument (fun b => K (.b₁ a b))) ∧
  (∀ a b, instrument (fun c => K (.a₂ a b c))) ∧
  (∀ a b c, instrument (fun reported => K (.b₃ a b c reported)))

/-- Unnormalized coefficient matrix at one terminal history. -/
noncomputable def branch (U : Input) (K : Protocol) (label : Label)
    (a : First) (b c : Binary) (reported : Label) : Gate :=
  (K (.b₃ a b c reported) * K (.b₁ a b)) *
    ((1/2 : ℂ) • U label) * (K (.a₂ a b c) * K (.a₀ a))ᵀ

def eliminatesWrongLabels (U : Input) (K : Protocol) : Prop :=
  ∀ label a b c reported, reported ≠ label → branch U K label a b c reported = 0

def exactTree (U : Input) : Prop := ∃ K, complete K ∧ eliminatesWrongLabels U K

def swapInput (U : Input) : Input := fun label => (U label)ᵀ

def exactTreeEitherDirection (U : Input) : Prop := exactTree U ∨ exactTree (swapInput U)

def orthogonalUnitaries (U : Input) : Prop :=
  (∀ i, (U i)ᴴ * U i = 1) ∧
  ∀ i j : Label, i ≠ j → ∑ k, ((U i)ᴴ * U j) k k = 0

/-- The universal physical target at the fixed 4,2,2,3 budget. -/
def UniversalExactTree : Prop :=
  ∀ U : Input, orthogonalUnitaries U → exactTreeEitherDirection U

/-- Every individual entry of a Kraus matrix in a complete instrument
    has norm at most one. -/
theorem instrument_entry_norm_le_one {N : Type*} [Fintype N] (K : N → Gate)
    (completeK : instrument K) (outcome : N) (row col : Fin 4) :
    ‖K outcome row col‖ ≤ 1 := by
  classical
  have diagonal := congrArg (fun M : Gate => (M col col).re) completeK
  have total : ∑ n, ∑ r, Complex.normSq (K n r col) = 1 := by
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] using diagonal
  have col_part (n : N) : 0 ≤ ∑ r, Complex.normSq (K n r col) :=
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have first := Finset.single_le_sum (f := fun r : Fin 4 => Complex.normSq (K outcome r col))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ row)
  have second := Finset.single_le_sum (f := fun n => ∑ r, Complex.normSq (K n r col))
    (fun n _ => col_part n) (Finset.mem_univ outcome)
  rw [total] at second
  have normsq := first.trans second
  change Complex.normSq (K outcome row col) ≤ 1 at normsq
  rw [← Complex.sq_norm] at normsq
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using normsq)

theorem complete_entry_norm_le_one (K : Protocol) (h : complete K) (slot : Slot)
    (row col : Fin 4) : ‖K slot row col‖ ≤ 1 := by
  cases slot with
  | a₀ a => exact instrument_entry_norm_le_one _ h.1 a row col
  | b₁ a b => exact instrument_entry_norm_le_one _ (h.2.1 a) b row col
  | a₂ a b c => exact instrument_entry_norm_le_one _ (h.2.2.1 a b) c row col
  | b₃ a b c reported => exact instrument_entry_norm_le_one _ (h.2.2.2 a b c) reported row col

section Topology

local instance : TopologicalSpace Gate := Pi.topologicalSpace
local instance : T2Space Gate := Pi.t2Space

variable {X I : Type*} [TopologicalSpace X]

private theorem entry_continuous {f : X → Gate} (h : Continuous f) (i j : Fin 4) :
    Continuous (fun x => f x i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp h)

private theorem gate_continuous {f : X → Gate} (h : ∀ i j, Continuous (fun x => f x i j)) :
    Continuous f :=
  continuous_pi (fun i => continuous_pi (h i))

private theorem gate_mul_continuous {f g : X → Gate} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) := by
  apply gate_continuous
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ (fun k _ => (entry_continuous hf i k).mul (entry_continuous hg k j))

private theorem gate_adjoint_continuous {f : X → Gate} (h : Continuous f) :
    Continuous (fun x => (f x)ᴴ) :=
  gate_continuous (fun i j => continuous_star.comp (entry_continuous h j i))

private theorem all_closed {pred : I → X → Prop}
    (closed : ∀ i, IsClosed { x | pred i x }) : IsClosed {x | ∀ i, pred i x} := by
  convert isClosed_iInter closed using 1
  ext x
  change (∀ i, x ∈ {y | pred i y}) ↔ _
  exact (Set.mem_iInter).symm

private theorem instrument_closed [Fintype I] (F : X → I → Gate)
    (continuous : ∀ i, Continuous (fun x => F x i)) :
    IsClosed {x | instrument (F x)} := by
  apply isClosed_eq ?_ continuous_const
  apply gate_continuous
  intro i j
  simp only [Matrix.sum_apply]
  exact continuous_finset_sum _ fun k _ => entry_continuous
    (gate_mul_continuous (gate_adjoint_continuous (continuous k)) (continuous k)) i j

private theorem node_closed {N : Type*} [Fintype N] (slots : N → Slot) :
    IsClosed {K : Protocol | instrument (fun n => K (slots n))} :=
  instrument_closed (X := Protocol) (I := N)
    (fun (K : Protocol) (n : N) => K (slots n)) (fun n => continuous_apply (slots n))

theorem complete_closed : IsClosed {K : Protocol | complete K} := by
  have c₀ := node_closed Slot.a₀
  have c₁ (a : First) := node_closed (Slot.b₁ a)
  have c₂ (a : First) (b : Binary) := node_closed (Slot.a₂ a b)
  have c₃ (a : First) (b c : Binary) := node_closed (Slot.b₃ a b c)
  have first : IsClosed {K : Protocol | ∀ a, instrument (fun b => K (.b₁ a b))} :=
    all_closed c₁
  have second : IsClosed {K : Protocol | ∀ a b, instrument (fun c => K (.a₂ a b c))} :=
    all_closed (fun a => all_closed (c₂ a))
  have terminal : IsClosed {K : Protocol | ∀ a b c, instrument (fun l => K (.b₃ a b c l))} :=
    all_closed (fun a => all_closed (fun b => all_closed (c₃ a b)))
  exact c₀.inter (first.inter (second.inter terminal))

theorem complete_compact : IsCompact {K : Protocol | complete K} := by
  let box : Set Protocol := Set.univ.pi fun _ : Slot =>
    Set.univ.pi fun _ : Fin 4 => Set.univ.pi fun _ : Fin 4 =>
      Metric.closedBall (0 : ℂ) 1
  have box_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply box_compact.of_isClosed_subset complete_closed
  intro K h
  exact fun slot _ row _ col _ => by
    simpa [Metric.mem_closedBall, dist_zero_right] using complete_entry_norm_le_one K h slot row col

private theorem branch_continuous {X : Type*} [TopologicalSpace X]
    (U : X → Input) (K : X → Protocol)
    (hu : ∀ label, Continuous (fun x => U x label))
    (hk : ∀ slot, Continuous (fun x => K x slot))
    (label : Label) (a : First) (b c : Binary) (reported : Label) :
    Continuous (fun x => branch (U x) (K x) label a b c reported) := by
  unfold branch
  refine gate_mul_continuous (gate_mul_continuous (gate_mul_continuous (hk _) (hk _)) ?_) ?_
  · apply gate_continuous
    intro i j
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      continuous_const.mul (entry_continuous (hu label) i j)
  · apply gate_continuous
    intro i j
    exact entry_continuous (gate_mul_continuous (hk _) (hk _)) j i

theorem exact_inputs_closed : IsClosed {U : Input | exactTree U} := by
  let feasible : Set Protocol := {K | complete K}
  letI : CompactSpace feasible := isCompact_iff_compactSpace.mp complete_compact
  let admits : Set (Input × feasible) :=
    {z | eliminatesWrongLabels z.1 z.2.val}
  have closed : IsClosed admits := by
    refine all_closed (fun label => all_closed (fun a => all_closed (fun b =>
      all_closed (fun c => all_closed (fun reported => ?_)))))
    by_cases wrong : reported ≠ label
    · have cont := branch_continuous Prod.fst (fun z : Input × feasible => z.2.val)
        (fun _ => (continuous_apply _).comp continuous_fst)
        (fun _ => (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd))
        label a b c reported
      have eq_set : {z : Input × feasible | reported ≠ label →
          branch z.1 z.2.val label a b c reported = 0} =
          {z | branch z.1 z.2.val label a b c reported = 0} := by
        ext z
        simp [wrong]
      rw [eq_set]
      exact isClosed_eq cont continuous_const
    · have all : {z : Input × feasible | reported ≠ label →
          branch z.1 z.2.val label a b c reported = 0} = Set.univ := by simp [wrong]
      rw [all]
      exact isClosed_univ
  have image_closed := isClosedMap_fst_of_compactSpace admits closed
  convert image_closed using 1
  ext U
  constructor
  · rintro ⟨K, h, succeeds⟩
    exact ⟨(U,⟨K,h⟩),succeeds,rfl⟩
  · rintro ⟨⟨V,K⟩, succeeds, same⟩
    change V = U at same
    subst V
    exact ⟨K.val,K.property,succeeds⟩

theorem exact_inputs_either_closed : IsClosed {U : Input | exactTreeEitherDirection U} := by
  have swap : Continuous swapInput := continuous_pi fun label => gate_continuous fun i j =>
    entry_continuous (continuous_apply label) j i
  exact exact_inputs_closed.union (exact_inputs_closed.preimage swap)

/-- Coverage by an exact family extends to all orthogonal unitary inputs
    in its closure for this single, fixed physical tree budget. -/
theorem universal_of_dense_exact (D : Set Input)
    (covers : ∀ U, orthogonalUnitaries U → U ∈ closure D)
    (succeeds : ∀ U ∈ D, exactTreeEitherDirection U) :
    UniversalExactTree := by
  intro U hU
  have include_closure := closure_minimal succeeds exact_inputs_either_closed
  exact include_closure (covers U hU)

end Topology

#print axioms instrument_entry_norm_le_one
#print axioms complete_compact
#print axioms exact_inputs_closed
#print axioms exact_inputs_either_closed
#print axioms universal_of_dense_exact

end LOCC.QuquartTree
