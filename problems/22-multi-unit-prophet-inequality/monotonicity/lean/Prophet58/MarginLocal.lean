import Prophet58.MarginGrid
import Prophet58.MarginProfile
import Prophet58.MarginEvidence

/-! Name the local tests that a failure of comparison would refute.
Every proposed witness involves just a finite set of data. Terms of
sequences and real functions away from their listed indices are unused. -/
namespace Prophet58.Margin
noncomputable section
open Ledger

def Rejected (first second : List Strip) (k n : ℕ) : Prop :=
  ∃ i j, k = i+1 ∧ n = i+j+2 ∧ 5 ≤ i+1 ∧ 13 ≤ j+2 ∧
    ((∃ x, (Margin.Hit first (i+1) (j+2) x ∨ Margin.Hit second (i+1) (j+2) x) ∧
      x.test = true ∧ ¬ x.grid) ∨
     (∃ r ∈ areas, Applicable (i+1) (j+2) r.left ∧ r.test = true ∧
      ¬ profileTest i j (r.amount (i+1) (j+2))))

theorem rejected {first second : List Strip} {k n : ℕ}
    (u : Missing first second k n) : Rejected first second k n := by
  obtain ⟨i,j,hk,hn,l,m,t⟩ := u
  refine ⟨i,j,hk,hn,l,m,?_⟩
  rcases t with ⟨x,h,ok,e⟩ | ⟨r,s,h,ok,e⟩
  · exact Or.inl ⟨x,h,ok,fun f => e (Box.grid_sound f)⟩
  exact Or.inr ⟨r,s,h,ok,fun f => e (profile_sound f)⟩

end
end Prophet58.Margin
