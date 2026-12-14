import Prophet58.LedgerMath

namespace Prophet58.Ledger
noncomputable section

/-- For an actual parameter pair, the displayed scalar inequalities of
the selected row hold with the **actual** D, including on an infinite ray. -/
def Encloses (k M : ℕ) (s : Slab) (x : Row) : Prop :=
  2 ≤ s.lo ∧ s.lo ≤ M ∧ M ≤ s.hi ∧ s.hi ≤ 6000 ∧ x ∈ s.rows ∧
  ((x.l = 0 ∧ x.u = 0 ∧ 64*M ≤ k ∧ s.hi ≤ 3000 ∧ x.bill = 0) ∨
   (1 ≤ x.l ∧ x.l ≤ k ∧ k ≤ x.u ∧ (6 ≤ s.lo ∨
        (s.lo = s.hi ∧ x.l = x.u ∧ x.l < 64*s.lo)))) ∧
  (x.lower:ℝ)/S ≤ cornerValue x.l s.lo ∧
  ((x.root:ℝ)+x.bill)/S + rowGap k M ≤ (x.lower:ℝ)/S

def Covered (k M : ℕ) (items : List Slab) :=
  ∃ s ∈ items, ∃ x, Encloses k M s x

theorem from_hit {items : List Slab} {k M : ℕ} (hk : 1 ≤ k)
    (h : Hit items k M) : Covered k M items := by
  obtain ⟨s,hs,hm,hm',ht,ht',x,hx,hl,hu,test⟩ := h
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨_,hpos⟩,hc⟩,q⟩ := test
  by_cases h₀ : x.l=0
  · simp only [if_pos h₀,Bool.and_eq_true,decide_eq_true_eq] at q
    omega
  simp only [if_neg h₀,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at q
  refine ⟨s,hs,x,hm,hm',ht,ht',hx,Or.inr ⟨by omega,hl,hu,by simpa only [and_assoc] using q.1⟩,
    corner_le hm hc,?_⟩
  have st := scalar (x := x) (u := x.u*s.hi) (v := x.u+s.hi) (by omega)
    hpos (by simpa only [Nat.mul_assoc] using q.2)
  exact le_trans (add_le_add le_rfl (budgets hk (by omega) hu ht)) st

theorem from_free {items : List Slab} {k M : ℕ} (hk : 1 ≤ k)
    (h : Hit items 0 M) (ray : 64*M ≤ k) : Covered k M items := by
  obtain ⟨s,hs,hm,hm',ht,ht',x,hx,hl,_,test⟩ := h
  have h₀ : x.l=0 := by omega
  simp only [checkRow,if_pos h₀,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨_,hpos⟩,hc⟩,⟨⟨hu,hb⟩,htu⟩,q⟩ := test
  refine ⟨s,hs,x,hm,hm',ht,ht',hx,Or.inl ⟨h₀,hu,ray,htu,hb⟩,
    corner_le hm hc,?_⟩
  have st := scalar (x := x) (u := s.hi) (v := 1) (by decide)
    hpos (by simpa using q)
  exact le_trans (add_le_add le_rfl (free_budget hk ht)) st

end
end Prophet58.Ledger
