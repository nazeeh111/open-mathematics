import WideExit

/-! Between leaves, the last affected negative step has a positive
child with a nonzero coordinate in that same gap. This child is
distinct from the chosen lowest branch. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q h m x y : Nat}

theorem SameGap.trans (a : r.SameGap p q) (b : r.SameGap q h) :
    r.SameGap p h := fun z u => (a z u).trans (b z u)

theorem Core.child_gap (c : r.Core) (s : r.Tip i) (t : r.Tip j)
    (l : i<h) (u : h<j) (w : r.straight h) (f : r.dir h=false)
    (b : k<r.len) (a : r.Direct h k) : r.SameGap h k := by
  obtain ⟨v,_,v1⟩ := c.inner_child s t l u w f b a
  have o := Nat.lt_trans u t.within
  exact fun _ q =>
    ⟨fun z1 => (c.inner_child q t z1 u w f b a).2.1,
      fun z1 => (c.inner_positive q t z1 v1 v o w a).2.1⟩

theorem Core.negative_source (c : r.Core) (s : r.Tip i) (t : r.Tip j)
    (l : i<h) (u : h<j) (w : r.straight h) (f : r.dir h=false)
    (b : x≤r.len) (z : r.wind x h≠0) :
    ∃ k, k<r.len ∧ r.Direct h k ∧ r.wind x k≠0 := by
  apply Classical.byContradiction
  intro no
  have m := Nat.lt_trans u t.within
  have val : total (r.signal h) x=total (fun _ => (0:Int)) r.len := by
    apply c.good.prefix_ports m w c.active b
    · exact fun k o d => (balanced_iff _ _ _).mpr (Classical.byContradiction fun nz =>
        no ⟨k,o,d,nz⟩)
    · intro k o d _
      exact Bool.noConfusion ((c.inner_child s t l u w f o d.1).1.symm.trans d.2)
    exact fun _ _ _ => rfl
  rw [total_nil (fun _ _ => rfl)] at val
  apply z
  rw [← balanced_iff,BalancedAt,val,(c.active h m w).2,f]
  simp

structure ReturnChild (r : Road) (p x y h k : Nat) : Prop where
  exit : r.WideExit p x y h
  bound : k<r.len
  pulse : r.straight k
  pos : r.dir k=true
  below : r.Direct h k
  separate : k≠p
  gap : r.SameGap p k
  zeroSide : ¬r.Beyond p k
  nonzero : r.wind x k≠0

theorem WideExit.central (z : r.WideExit p x y h) (c : r.Core)
    (a : r.NearArm p m) (b : r.Rim p x y) (s : r.Tip i) (t : r.Tip j)
    (l : i<p) (u : p<j) : ∃ k, r.ReturnChild p x y h k := by
  have o := (z.gap _ s).mp l
  have q := mt (z.gap _ t).mpr (Nat.not_lt_of_ge (Nat.le_of_lt u))
  have w : h≠j := by
    intro eq
    have b2 := Nat.le_of_lt (Nat.lt_trans z.afterFirst z.bound)
    exact z.value ((show r.Tip h from eq.symm ▸ t).zero _ b2)
  have v : h<j := by omega
  have b1 := Nat.le_of_lt (Nat.lt_trans z.afterFirst z.bound)
  obtain ⟨k,o1,d,n⟩ := c.negative_source s t o v z.mark z.neg b1 z.value
  have diff : k≠p := by
    intro e
    subst k
    exact n (b.flat a.toTwig c b1 (.inl (Nat.le_refl _)))
  exact ⟨k,z,o1,c.good.child z.bound o1 z.mark d.1.2,
    (c.inner_child s t o v z.mark z.neg o1 d).1,d,diff,
    z.gap.trans (c.child_gap s t o v z.mark z.neg o1 d),
    fun h1 => n (z.finish _ o1 d h1),n⟩

#print axioms WideExit.central

end Morgan.Bank.Road
