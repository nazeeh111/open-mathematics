import TurnBarrier

/-! A direct join between the two opposite-sign ends of a group return. The block may contain nonleaves and have nonzero initial height offset. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q : Nat}

/-- Two consecutive crossings at opposite ends of a window.
The gap test uses the original group, before restriction. -/
structure MixedReturn (r : Road) (p i j : Nat) : Prop extends r.Window i j where
  lt : i<j
  ends : (p=i ∧ r.dir i=true ∧ r.Port i j) ∨
    (p=j ∧ r.dir j=true ∧ r.Port j i)
  opposite : r.weight j= -r.weight i
  between : ∀ k, i<k → k<j → ¬r.Member p k

theorem MixedReturn.parent_step (d : r.MixedReturn p i j) : r.Branch p := by
  have h := d.lt
  have u := d.bound
  rcases d.ends with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨by omega,d.first⟩
  exact ⟨u,d.last⟩

theorem MixedReturn.children (d : r.MixedReturn p i j) (c : r.Core)
    (w : r.Clip i (j+1)) (m : k<r.len) (v : r.Direct p k) : i≤k ∧ k≤j := by
  have t := d.parent_step
  have l := d.lt
  have u := d.bound
  apply Classical.byContradiction
  intro no
  rcases d.ends with ⟨a,_,g⟩|⟨a,_,g⟩
  · subst p
    have e := (c.good.reversed_arms (by omega : i<r.len) u d.first g.1.1 d.opposite).1
    exact t.blocks_turn c.good m u v g.1.1 (by omega) (.inl rfl) (.inr rfl) e
      (w.away k m v.1.1.symm (by omega))
  subst p
  have x := d.opposite
  have e := (c.good.reversed_arms u (by omega : i<r.len) d.last g.1.1 (by omega)).2
  exact t.blocks_turn c.good m (by omega : i<r.len) v g.1.1 (by omega) (.inr rfl)
    (.inl rfl) e (w.away k m (v.1.1.symm.trans g.1.1.1) (by omega)).flip_join

theorem MixedReturn.alone (d : r.MixedReturn p i j) (c : r.Core)
    (w : r.Clip i (j+1)) : r.PrimitiveWindow i j := by
  refine d.toWindow.group_primitive c d.lt d.parent_step ?_ ?_
    (fun _ => d.children c w) d.between
  · have := d.order
    rcases d.ends with ⟨a,_⟩|⟨a,_⟩ <;> omega
  rcases d.ends with ⟨a,h,_⟩|⟨a,_,h⟩
  · exact .inl ⟨a,a.symm ▸ h⟩
  exact .inr (a.symm ▸ h)

theorem MixedReturn.signs (d : r.MixedReturn p i j) : r.dir i≠r.dir j := by
  rcases d.ends with ⟨_,h,t⟩|⟨_,h,t⟩ <;> simp [h,t.2]

theorem MixedReturn.turn (d : r.MixedReturn p i j) (c : r.Core)
    (w : r.Clip i (j+1)) : r.read i (j+1)=2 := by
  have l := d.lt
  have u := d.bound
  have x : r.dir j=r.dir (j+1) := d.last
  rcases d.ends with ⟨e,h,t⟩|⟨e,h,t⟩
  · have a := (c.good.reversed_arms (by omega : i<r.len) u d.first t.1.1 d.opposite).1
    exact (c.good.contact (by omega : i≤r.len) u w.switch h (x.symm.trans t.2) a).mark
  have z := d.opposite
  have a := (c.good.reversed_arms u (by omega : i<r.len) d.last t.1.1 (by omega)).2
  exact (c.good.contact u (by omega : i≤r.len) (by simp [w.switch]) (x.symm.trans h) t.2 a).back

/-- No assumption on the terminal family of the shortened path.
Its new interior zeros cause no problem, since charge is read
on the removed piece, where the group count proves primitivity. -/
theorem MixedReturn.solve (d : r.MixedReturn p i j) (c : r.Core)
    (w : r.Clip i (j+1)) (z : r.ConstantAt i j i)
    (l : 0<i ∨ j+1<r.len) (ih : ActiveBefore r.len) : r.Paper :=
  (d.alone c w).clip_turn c z d.signs (d.turn c w) w l ih

#print axioms MixedReturn.solve
end Morgan.Bank.Road
