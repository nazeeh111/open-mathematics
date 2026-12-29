import CutSides

/-! A common cut from pairwise compatibility. Moving to a good side of one failed group preserves every previous success unless two groups require opposite sides of their connecting path. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y : Nat}

/-- A numerical failure at p for a particular side of its edge. The
witness may use any starting cut on that side. -/
structure Rejects (r : Road) (p x : Nat) : Prop where
  needed : r.Needed p
  pos : r.dir p=true
  bad : ∃ z i j, z≤r.len ∧ r.groupCut p x=r.groupCut p z ∧
    r.ReturnPair z (r.fromCut z) p i j ∧ (p=i ∨ p=j) ∧ ¬r.OrderedEnds i j

theorem Rejects.move (h : r.Rejects p x) (e : r.groupCut p y=r.groupCut p x) :
    r.Rejects p y := by
  obtain ⟨z,i,j,l,f,b⟩ := h.bad
  exact ⟨h.needed,h.pos,z,i,j,l,e.trans f,b⟩

def Conflict (r : Road) :=
  (∃ p, r.Rejects p p ∧ r.Rejects p (p+1)) ∨
  ∃ p q, p≠q ∧ r.Rejects p q ∧ r.Rejects q p

theorem Rejects.repair (a : r.Rejects p x) (c : r.Core) (l : x≤r.len)
    (no : ¬r.Conflict) :
    ∃ y, y≤r.len ∧ ¬r.Rejects p y ∧ ∀ q, r.Rejects q y → r.Rejects q x := by
  have u : ∃ y, limb p y ∧ ¬r.Rejects p y := by
    by_cases f : r.Rejects p p
    · exact ⟨_,.inr rfl,fun g => no (.inl ⟨p,f,g⟩)⟩
    exact ⟨_,.inl rfl,f⟩
  obtain ⟨y,m,s⟩ := u
  have b := a.needed.step
  refine ⟨y,m.bound b.within,s,?_⟩
  intro q g
  have e : p≠q := by rintro rfl; exact s g
  have t := g.needed.step
  have f := g.move (c.other_side b t a.pos e m).symm
  rcases c.sides b t a.pos g.pos e l with h|h
  · exact (no (.inr ⟨p,q,e,a.move h.symm,f⟩)).elim
  exact f.move h

theorem Core.common_cut (c : r.Core) (no : ¬r.Conflict) (n : Nat) :
    ∃ x, x≤r.len ∧ ∀ p, p<n → ¬r.Rejects p x := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨x,l,v⟩ := ih
    by_cases a : r.Rejects n x
    · obtain ⟨y,b,s,t⟩ := a.repair c l no
      refine ⟨y,b,?_⟩
      intro p h q
      by_cases e : n=p
      · subst p;exact s q
      exact v p (by omega) (t p q)
    refine ⟨x,l,?_⟩
    intro p h q
    by_cases e : n=p
    · subst p;exact a q
    exact v p (by omega) q

theorem Residual.conflict (d : r.Residual) : r.Conflict := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x,l,t⟩ := d.toCore.common_cut no r.len
  obtain ⟨p,i,j,a,b,f,m,g⟩ := d.forced_pair l
  exact t p a.step.within ⟨a,b,x,i,j,l,rfl,f,m,g⟩

#print axioms Residual.conflict
end Morgan.Bank.Road
