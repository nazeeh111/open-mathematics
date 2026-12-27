import InsideCancel
import ChainRange

/-! For every visit admitting a shortcut either arm suffices.
In a shortest failure every such visit below an exterior branch
must therefore contain a positive step on that very chain. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p m x y : Nat}

theorem InsidePass.inner (v : r.InsidePass p m i j) (d : r.Residual)
    (t : r.Twig p) (a : limb p m) (q : r.freePair i j) :
    ¬r.ClearRange m i j := by
  intro z
  have c := d.toCore
  have li := Nat.lt_trans v.lt v.last
  obtain ⟨l,u⟩ := v.internal t c
  have s := t.leaves i li v.into
  have w := t.leaves j v.last v.out
  have g := t.port c li v.into
  have h := t.port c v.last v.out
  have x1 := (v.left.resolve_left (fun e => v.into.diff e.1)).2
  have x2 := (v.right.resolve_left (fun e => v.out.diff e.1)).2
  have d1 : r.Door p i m (i+1) := ⟨t.within,li,t.pulse,g.1,a,.inr rfl,x1⟩
  have d2 : r.Door p j m j := ⟨t.within,v.last,t.pulse,h.1,a,.inl rfl,x2⟩
  have b : r.InsideZero i j := by
    intro k lo hi mark
    have b1 := Nat.le_of_lt v.lt
    exact ⟨z.transfer c d1 g.2 s b1 v.last v.off k (Nat.le_of_lt lo) (Nat.le_of_lt hi) mark,
      z.transfer c d2 h.2 s b1 v.last v.off k (Nat.le_of_lt lo) (Nat.le_of_lt hi) mark⟩
  exact d.missing (b.shorten (s.clips w c t.within t.pulse v.into v.out v.lt q)
    c l u s w d.shorter)

theorem InsidePass.either_arm (v : r.InsidePass p m i j) (d : r.Residual)
    (t : r.Twig p) (a : limb p m) (b : limb p x) (q : r.freePair i j) :
    ¬r.ClearRange x i j := by
  by_cases h : x=m
  · subst x; exact v.inner d t a q
  exact v.no_clear d t a b h q

theorem Residual.stuck (d : r.Residual) (t : r.Twig p)
    (b : limb p x) : ¬r.ClearAway p x := by
  intro z
  obtain ⟨m,i,j,f,v,q,_⟩ := d.route t
  exact v.either_arm d t f.arm b q (z i j (t.leaves i (Nat.lt_trans v.lt v.last) v.into)
    (t.leaves j v.last v.out) v.off)

theorem InsidePass.on_chain (v : r.InsidePass p m i j) (d : r.Residual)
    (t : r.Twig p) (a : limb p m) (q : r.freePair i j)
    (u : r.OuterBranch e) (h : r.touch e p) : r.MarkBetween e p i j := by
  obtain ⟨x,r1⟩ := d.toCore.follow u t.within h
  apply Classical.byContradiction
  intro no
  exact v.either_arm d t a r1.arm q (r1.zero i j
    (t.leaves i (Nat.lt_trans v.lt v.last) v.into) (t.leaves j v.last v.out) v.off no)

theorem Residual.no_outer_twig (d : r.Residual) (u : r.OuterBranch e) :
    ¬r.Twig e := by
  intro t
  obtain ⟨x,a,z⟩ := u.plain
  exact d.stuck t a (z.away _ (a.bound u.within))

theorem Residual.no_inner_twig (d : r.Residual) (z : r.OuterLast e)
    (l : k<r.len) (w : r.Direct e k) (b : p<r.len) (v : r.Direct k p) :
    ¬r.Twig p := by
  intro t
  obtain ⟨_,x,a,y⟩ := z.grandchild d.toCore l w b v
  exact d.stuck t a y

#print axioms InsidePass.on_chain
#print axioms Residual.no_outer_twig
#print axioms Residual.no_inner_twig

end Morgan.Bank.Road
