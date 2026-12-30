import BandEdge

/-! A projected edge that starts at the origin cannot account for the whole interval occupied by its subtree if it is confined between leaves. This also covers traversals that are not leaves. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y h : Nat}

theorem Central.no_end (b : r.Central p) (c : r.Core)
    (l : k<r.len) (v : r.Member p k) (w : limb k x) : ¬r.external x := by
  intro g
  have m : r.Member p p := .inl ⟨rfl,b.pos⟩
  obtain ⟨y,f,u⟩ := v.arms m c b.toBranch l b.within w
  have z := c.on_edge (f.bound b.within) (u.symm.trans g.at_zero)
  obtain ⟨i,j,_,t,h,q⟩ := b.between
  have := t.within
  unfold limb at f
  omega

theorem Extremes.internal (f : r.Extremes p i j) (c : r.Core) (z : r.Confined p) :
    0<i ∧ j+1<r.len := by
  have g := f.group z c
  have m := f.bound
  have t := f.order
  have w := f.step.no_end c (by omega : i<r.len) g.first (x:=i) (.inl rfl)
  have v := f.step.no_end c m g.last (x:=j+1) (.inr rfl)
  unfold external at w v
  omega

theorem Extremes.usable (f : r.Extremes p i j) (c : r.Core) (z : r.Confined p)
    (t : r.ClearCentral i) : r.BandWindow i j := by
  have b := z.range_band f
  obtain ⟨a,u⟩ := f.internal c z
  refine ⟨((f.group z c).window c).toWindow,a,u,b,?_⟩
  obtain ⟨x,y,l,m,w,g⟩ := b
  intro k h v s
  exact t.interval c (by omega) l m k (by omega) (by omega) s

/-- The missing step must lie below a different central edge. -/
theorem Extremes.overhang (f : r.Extremes p i j) (d : r.Residual) (z : r.Confined p)
    (t : r.ClearCentral i) :
    ∃ k, k<r.len ∧ (k<i ∨ j<k) ∧
      ∃ q, r.Central q ∧ r.transit p q ∧ r.touch q k := by
  have v := f.group z d.toCore
  have g := f.usable d.toCore z t
  have w : ∃ k, k<r.len ∧ (k<i ∨ j<k) ∧ r.touch p k := by
    apply Classical.byContradiction
    intro no
    have i0 := f.order
    have j0 := f.bound
    have s : r.Rim p i j := ⟨f.first.1,f.last.1,f.bound,
      fun k b h => no ⟨k,by omega,.inl b,h⟩,fun k b o h => no ⟨k,o,.inr b,h⟩⟩
    exact d.missing (s.shorten_group v g d.toCore d.shorter)
  obtain ⟨k,l,y,a⟩ := w
  refine ⟨k,l,y,?_⟩
  apply Classical.byContradiction
  intro no
  have u : r.Unbroken p k := ⟨a,fun q b g h => no ⟨q,b,g,h⟩⟩
  rcases y with h|h
  · exact f.early _ h u
  exact f.late _ h l u

theorem FirstCut.overhang (f : r.FirstCut p i j) (d : r.Residual)
    (z : r.Confined p) :
    ∃ k, j<k ∧ k<r.len ∧ ∃ q, r.Central q ∧ r.transit p q ∧ r.touch q k := by
  obtain ⟨k,l,u,q,a,w,b⟩ := f.toExtremes.overhang d z (f.clear d.toCore).1
  exact ⟨k,u.resolve_left (fun h => f.begin k h ⟨l,q,a,b⟩),l,q,a,w,b⟩

#print axioms FirstCut.overhang
end Morgan.Bank.Road
