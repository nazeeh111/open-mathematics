import VisitPressure

/-! Inside a leaf interval the zero test may ignore every negative
coordinate. Grouping descendants by their first child recovers
the omitted equations. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p h m x : Nat}

def ZeroPositive (r : Road) (x i j : Nat) :=
  ∀ h, i<h → h<j → r.straight h → r.dir h=true → r.wind x h=0

theorem Core.clear_iff (c : r.Core) (s : r.Tip i) (t : r.Tip j)
    (b : x≤r.len) : r.ClearRange x i j ↔ r.ZeroPositive x i j := by
  refine ⟨fun z k l u w _ => z k (Nat.le_of_lt l) (Nat.le_of_lt u) w,?_⟩
  intro z k l h w
  by_cases k1 : k=i
  · subst k;exact s.zero _ b
  by_cases k2 : k=j
  · subst k;exact t.zero _ b
  have a : i<k := by omega
  have a1 : k<j := by omega
  have m := Nat.lt_trans a1 t.within
  cases f : r.dir k
  · have val : total (r.signal k) x = total (fun _ => (0:Int)) r.len := by
      apply c.good.prefix_ports m w c.active b
      · intro q o d
        obtain ⟨v,u1,u2⟩ := c.inner_child s t a a1 w f o d
        exact (balanced_iff _ _ _).mpr (z _ u1 u2 (c.good.child m o w d.1.2) v)
      · intro q o d _
        have v := (c.inner_child s t a a1 w f o d.1).1
        exact Bool.noConfusion (v.symm.trans d.2)
      exact fun _ _ _ => rfl
    rw [total_nil (fun _ _ => rfl)] at val
    rw [← balanced_iff,BalancedAt,val,(c.active k m w).2,f]
    simp
  exact z _ a a1 w f

theorem InsidePass.pressure (v : r.InsidePass p m i j) (d : r.Residual)
    (t : r.Twig p) (a : limb p m) (l : limb p x) (q : r.freePair i j) :
    ∃ h, i<h ∧ h<j ∧ r.straight h ∧ r.dir h=true ∧ r.wind x h≠0 := by
  apply Classical.byContradiction
  intro no
  apply v.either_arm d t a l q
  apply (d.toCore.clear_iff (t.leaves _ (Nat.lt_trans v.lt v.last) v.into)
    (t.leaves _ v.last v.out) (l.bound t.within)).mpr
  exact fun h b1 b2 w f => Classical.byContradiction fun z =>
    no ⟨h,b1,b2,w,f,z⟩

theorem Residual.both_pressures (d : r.Residual) (t : r.Twig p) :
    ∃ i j m, r.FarArm p m ∧ r.InsidePass p m i j ∧ r.freePair i j ∧
      ∀ x, limb p x → ∃ h, i<h ∧ h<j ∧ r.straight h ∧ r.dir h=true ∧ r.wind x h≠0 := by
  obtain ⟨m,i,j,f,v,q,_⟩ := d.route t
  exact ⟨i,j,m,f,v,q,fun _ b => v.pressure d t f.arm b q⟩

#print axioms Core.clear_iff
#print axioms Residual.both_pressures

end Morgan.Bank.Road
