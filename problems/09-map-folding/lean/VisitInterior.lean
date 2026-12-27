import SideReduction

/-! No leaf-to-leaf visit on a lowest branch can include a terminal step.
Every physically closable one on the nonzero side forces a route. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m : Nat}

theorem InsidePass.internal (v : r.InsidePass p m i j) (t : r.Twig p)
    (c : r.Core) : 0<i ∧ j+1<r.len := by
  have u := v.last
  have l := Nat.lt_trans v.lt u
  have lt := v.lt
  have x := t.leaves i l v.into
  have z := t.leaves j u v.out
  have d := t.port c l v.into
  have e := t.port c u v.out
  have l1 : 0<i := by
    by_cases a1 : i=0
    · have := c.edge_sibling t.within t.pulse l u d e (.inl rfl) (.inl a1)
      exact (c.not_both_tips (a1 ▸ x) ((by omega : j=r.len-1) ▸ z)).elim
    omega
  have u1 : j+1<r.len := by
    by_cases a1 : j+1=r.len
    · have := c.edge_sibling t.within t.pulse u l e d (.inr rfl) (.inr a1)
      omega
    omega
  exact ⟨l1,u1⟩

theorem Residual.every_visit (d : r.Residual) (v : r.InsidePass p m i j)
    (t : r.FarArm p m) (f : r.Clip i (j+1)) : r.Route p i j := by
  obtain ⟨l,u⟩ := v.internal t.toTwig d.toCore
  apply Classical.byContradiction
  intro g
  exact d.missing ((v.cancelled t d.toCore g).shorten f d.toCore l u
    (t.leaves _ (Nat.lt_trans v.lt v.last) v.into) (t.leaves _ v.last v.out) d.shorter)

theorem Residual.each_arm (d : r.Residual) (t : r.FarArm p m) :
    ∃ i j, r.InsidePass p m i j ∧ r.Clip i (j+1) ∧ r.Route p i j := by
  have y := t.covered d.toCore
  obtain ⟨a,b,h⟩ := y.pair t.toTwig d.good t.arm d.noOnly
  obtain ⟨i,j,v,q⟩ := h.ear t.toTwig d.good t.arm y
  have x := t.leaves _ (Nat.lt_trans v.lt v.last) v.into
  have z := t.leaves _ v.last v.out
  have f := x.clips z d.toCore t.within t.pulse v.into v.out v.lt q
  exact ⟨i,j,v,f,d.every_visit v t f⟩

#print axioms Residual.every_visit
#print axioms Residual.each_arm

end Morgan.Bank.Road
