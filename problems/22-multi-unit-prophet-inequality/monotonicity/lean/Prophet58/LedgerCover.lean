import Prophet58.Rows
import Prophet58.LedgerData

namespace Prophet58.Ledger

/-- The inputs are the 17,835 rows in LedgerData.lean. The two
integer arguments k,M are unrestricted above apart from the domain
of Proposition 5.3. The result gives a row, the true domain tests and
the two scalar inequalities for that pair. -/
theorem bounded (k M : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ M)
    (h : M ≤ 3000 ∨ (k ≤ 15 ∧ M ≤ 6000)) :
    Covered k M list1 ∨ Covered k M list2 ∨ Covered k M list5 ∨
    Covered k M list16 ∨ Covered k M list0 := by
  have ht : M ≤ 6000 := by omega
  by_cases h1 : k=1
  · exact Or.inl (from_hit hk (stripe_sound verified1 le_rfl hk
        (fun _ _ => show k ≤ 1 by omega) hm ht))
  right
  by_cases h2 : k ≤ 4
  · exact Or.inl (from_hit hk (stripe_sound verified2 le_rfl (by omega)
        (fun _ _ => h2) hm ht))
  right
  by_cases h5 : k ≤ 15
  · exact Or.inl (from_hit hk (stripe_sound verified5 le_rfl (by omega)
        (fun _ _ => h5) hm ht))
  right
  have hu : M ≤ 3000 := by omega
  by_cases h16 : k < 64*M
  · left
    exact from_hit hk (stripe_sound verified16 (by omega) (by omega)
        (fun t h => show k ≤ 64*t-1 by omega) hm hu)
  exact Or.inr (from_free hk
    (stripe_sound verified0 (by omega) le_rfl (fun _ _ => le_rfl) hm hu) (by omega))

end Prophet58.Ledger
