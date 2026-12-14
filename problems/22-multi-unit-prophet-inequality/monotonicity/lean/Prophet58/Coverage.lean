import Prophet58.LedgerCover
import Prophet58.RegionCover

/-! Unconditional statement of what is verified about the scalar tables. -/
namespace Prophet58.Ledger

def BoundedTable (k M : ℕ) :=
  Covered k M list1 ∨ Covered k M list2 ∨ Covered k M list5 ∨
    Covered k M list16 ∨ Covered k M list0

def ContinuousTable (k M : ℕ) :=
  ∃ x ∈ regions, Applicable k M x ∧ checkBand x = true ∧
    (x.total:ℝ)/H + 1/1000 ≤ (x.loss:ℝ)/S

/-- A row that applies to the actual pair and meets the required margin
exists in one of the two supplied tables. All scalar checks and the cover
are verified in Lean. Programs verifying the local dynamic and analytic
bounds represented by those scalars are external to this theorem. -/
theorem tables (k M : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ M) :
    BoundedTable k M ∨ ContinuousTable k M := by
  by_cases ht : M ≤ 3000 ∨ (k ≤ 15 ∧ M ≤ 6000)
  · exact Or.inl (bounded k M hk hm ht)
  exact Or.inr (continuous_regions k M hk (by omega))

end Prophet58.Ledger
