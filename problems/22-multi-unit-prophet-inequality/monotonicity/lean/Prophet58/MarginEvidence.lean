import Prophet58.MarginBoxTest
import Prophet58.MarginInterior
import Prophet58.MarginCover

/-! For strict comparison it suffices to exhibit function inequalities
for the ranges selected by a pair of budgets. Existence of the local
functions is a mathematical obligation left to the cost computations. -/
namespace Prophet58.Margin
noncomputable section
open Ledger

variable {first second : List Strip} {k n : ℕ}

def Missing (first second : List Strip) (k n : ℕ) : Prop :=
  ∃ i j, k = i+1 ∧ n = i+j+2 ∧ 5 ≤ i+1 ∧ 13 ≤ j+2 ∧
    ((∃ x, (Margin.Hit first (i+1) (j+2) x ∨ Margin.Hit second (i+1) (j+2) x) ∧
      x.test = true ∧ ¬ x.witness) ∨
     (∃ r ∈ areas, Applicable (i+1) (j+2) r.left ∧ r.test = true ∧
      ¬ Interior i j (r.amount (i+1) (j+2))))

theorem witness_failure (hk : 1 ≤ k) (ht : k ≤ n) (hf : ¬ Strict k n)
    (u : Excess first second k n) : Missing first second k n := by
  have d : ¬ Reach.outer k n := fun a => hf (IID.outer_gap hk ht a)
  obtain ⟨i,j,rfl,rfl,b,entry,_,_,⟨C⟩,high⟩ := u
  unfold Reach.outer at d
  have l : 5 ≤ i+1 := by omega
  have m : 13 ≤ j+2 := by omega
  refine ⟨i,j,rfl,rfl,l,m,?_⟩
  rcases entry with ⟨x,h,ok,_,rfl⟩ | ⟨r,s,h,ok,rfl⟩
  · refine Or.inl ⟨x,h,ok,fun e => (not_le.mpr (high C)) (Box.sound C ?_ ok e)⟩
    rcases h with ⟨_,_,_,_,_,a⟩|⟨_,_,_,_,_,a⟩ <;> exact a
  refine Or.inr ⟨r,s,h,ok,fun e => (not_le.mpr (high C)) ?_⟩
  push_cast
  exact Interior.sound C (by omega) (by omega) e

theorem explicit_reduction
    (p : cover 5 (fun _ => 15) 6000 13 first = true)
    (q : cover 16 (fun t => 44*t-1) 3000 13 second = true)
    (hk : 1 ≤ k) (ht : k ≤ n) :
    Strict k n ∨ (Excess first second k n ∧ Missing first second k n) := by
  by_cases h : Strict k n
  · exact Or.inl h
  have u := (alternative p q hk ht).resolve_left h
  exact Or.inr ⟨u,witness_failure hk ht h u⟩

end
end Prophet58.Margin
