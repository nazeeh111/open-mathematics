import BranchCharge

/-! The two end pulses are a positive step and its only negative
child, or the two negative children of one negative parent. -/
namespace Morgan.Bank.Road
open Sweep

variable {r : Road} {i j k x y : Nat}

def external (r : Road) (x : Nat) := x=0 ∨ x=r.len

def Paired (r : Road) (i j : Nat) :=
  r.dir i=true ∧ r.Port i j ∧ ∀ k, k<r.len → r.Port i k → k=j

def Siblings (r : Road) (i j : Nat) :=
  ∃ k, k<r.len ∧ r.straight k ∧ r.dir k=false ∧ r.Port k i ∧ r.Port k j ∧
    ∀ h, h<r.len → r.Port k h → h=i ∨ h=j

theorem external.at_zero (u : r.external x) : r.EqualWind x 0 := by
  intro i l _
  rcases u with rfl|rfl
  · rfl
  rw [wind_end l,wind_zero]

theorem Core.bound (c : r.Core) : 1<r.len := c.long

theorem Core.first_parent (c : r.Core) (h : r.dir 0=false) :
    ∃ k, k<r.len ∧ r.straight k ∧ r.Port k 0 := by
  have l := c.ends.1
  suffices ∃ i, i<r.len ∧ r.straight i ∧ r.transit i 0 by
    obtain ⟨i,u,p,d⟩ := this
    obtain ⟨k,t,f,v⟩ := c.good.parent u p d
    exact ⟨k,t,f,v,h⟩
  apply Classical.byContradiction
  intro d
  have e : r.EqualWind 1 0 := by
    intro i u p
    have z : ¬r.transit i 0 := fun t => d ⟨i,u,p,t⟩
    rw [wind_zero,wind_eq_zero,crossing,total_step,signal_off z,Int.add_zero]
    by_cases t : i<1
    · have f : i=0 := by omega
      subst i
      simp [t,total,(c.active _ l c.first).2,h]
    rw [if_neg t];rfl
  have := c.on_edge l e
  have := c.bound
  omega

theorem Core.positive_end (c : r.Core) (l : i<r.len) (p : r.straight i)
    (t : r.dir i=true) (e : limb i x) (m : r.external x)
    (u : j<r.len) (d : r.Port i j) : j≠i ∧ (j=0 ∨ j=r.len-1) := by
  obtain ⟨b,v,h⟩ := d.1.1.both e
  have f : r.Door i j x b := ⟨l,u,p,d.1,e,v,h⟩
  have z := f.roof c ((e.constant p).trans t) (d.negative c.good l p u v)
  have := c.on_edge (v.bound u) (z.trans m.at_zero)
  refine ⟨Ne.symm d.1.1.diff,?_⟩
  unfold limb at v
  omega

theorem Core.positive_start (c : r.Core) (t : r.dir 0=true) :
    r.Paired 0 (r.len-1) := by
  have v (k : Nat) (l : k<r.len) (p : r.Port 0 k) : k=r.len-1 := by
    have := c.positive_end c.ends.1 c.first t (.inl rfl) (.inl rfl) l p
    omega
  obtain ⟨j,u,d⟩ := c.good.has_port c.ends.1 c.first c.active t
  exact ⟨t,v j u d ▸ d,v⟩

theorem Core.positive_finish (c : r.Core) (t : r.dir (r.len-1)=true) :
    r.Paired (r.len-1) 0 := by
  have z := c.ends.1
  have m : r.len-1<r.len := by omega
  have v (k : Nat) (l : k<r.len) (p : r.Port (r.len-1) k) : k=0 := by
    have := c.positive_end m c.ends.2 t (.inr rfl) (.inr (by omega)) l p
    omega
  obtain ⟨j,u,d⟩ := c.good.has_port m c.ends.2 c.active t
  exact ⟨t,v j u d ▸ d,v⟩

theorem Core.negative_ends (c : r.Core) (h : r.dir 0=false) (t : r.dir (r.len-1)=false) :
    r.Siblings 0 (r.len-1) := by
  obtain ⟨k,l,s,d⟩ := c.first_parent h
  obtain ⟨a,e,f⟩ := d.1.1.covered (b:=0) (.inl rfl)
  have z := c.ends.1
  have p : r.Door k 0 a 0 := ⟨l,z,s,d.1,e,.inl rfl,f⟩
  have b : r.dir k=false := by
    cases x : r.dir k
    · rfl
    have q := p.roof c ((e.constant s).trans x) h
    have n := c.on_edge (e.bound l) q.symm
    have y := d.1.1.diff
    unfold limb at e
    have w : k=r.len-1 := by omega
    exact Bool.noConfusion ((w ▸ x : r.dir (r.len-1)=true).symm.trans t)
  have w (j : Nat) (u : j<r.len) (v : r.Port k j) : j=0 ∨ j=r.len-1 := by
    obtain ⟨y,r1,r2⟩ := v.1.1.both e
    have q : r.Door k j a y := ⟨l,u,s,v.1,e,r1,r2⟩
    have := c.on_edge (r1.bound u) (q.shared p c (v.negative c.good l s u r1) h)
    unfold limb at r1
    omega
  obtain ⟨j,u,v,n⟩ := c.good.other_port l s c.active z d b
  exact ⟨k,l,s,b,d,(w j u v).resolve_left n ▸ v,w⟩

theorem Core.ends_pair (c : r.Core) :
    r.Paired 0 (r.len-1) ∨ r.Paired (r.len-1) 0 ∨ r.Siblings 0 (r.len-1) := by
  cases h : r.dir 0
  · cases t : r.dir (r.len-1)
    · exact .inr (.inr (c.negative_ends h t))
    exact .inr (.inl (c.positive_finish t))
  exact .inl (c.positive_start h)

#print axioms Core.ends_pair
end Morgan.Bank.Road
