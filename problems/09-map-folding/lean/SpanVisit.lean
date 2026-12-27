import TwinVisit
import SpanValue

/-! A positive parent standing outside all leaves is reducible whenever
one of its two arms has zero cut coordinates between leaves. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y : Nat}

theorem OuterStep.outlying (o : r.OuterStep p) (t : r.Twig p) : r.Outlying p := by
  by_cases b : ∀ i, i<r.len → r.transit p i → p<i
  · exact .inl b
  right
  intro i u d
  apply Classical.byContradiction
  intro h
  apply b
  intro j l e
  have := o j i (t.leaves _ l e) (t.leaves _ u d)
  omega

theorem Twig.lower_zero (t : r.Twig p) (c : r.Core)
    (b : limb p x) (z : r.LevelSpan (r.pole x true))
    (l : i<r.len) (d : r.transit p i) (a : limb i y) (u : r.contains x y) :
    r.LevelSpan (r.wind y) := by
  have h := t.port c l d
  have f : r.Door p i x y := ⟨t.within,l,t.pulse,h.1,b,a,u⟩
  have q := f.transfer c z
  have s := h.negative c.good t.within t.pulse l a
  rwa [pole_eq s] at q

theorem InsidePass.use_opposite (v : r.InsidePass p m i j) (c : r.Core)
    (t : r.Twig p) (a : limb p m) (b : limb p x) (n : x≠m)
    (z : r.LevelSpan (r.pole x true)) (q : r.freePair i j)
    (ih : ActiveBefore r.len) : r.Paper := by
  obtain ⟨w,h⟩ := v.other_side c t a b n
  obtain ⟨l,u⟩ := v.internal t c
  have li := Nat.lt_trans v.lt v.last
  have y1 := t.lower_zero c b z li v.into (.inl rfl) w
  have y2 := t.lower_zero c b z v.last v.out (.inr rfl) h
  have s := t.leaves i li v.into
  have r1 := t.leaves j v.last v.out
  have d : r.Cancelled i j := by
    intro k o e mark
    rw [balanced_iff,balanced_iff]
    exact ⟨y1.zero (Nat.le_of_lt li) s r1 o e mark,y2.zero v.last s r1 o e mark⟩
  exact d.shorten (s.clips r1 c t.within t.pulse v.into v.out v.lt q) c l u s r1 ih

theorem Twig.flat_side (t : r.Twig p) (c : r.Core) (w : ∀ i j, ¬r.Only i j)
    (a : r.dir p=true) (o : r.OuterStep p) (b : limb p x)
    (z : r.LevelSpan (r.wind x)) (ih : ActiveBefore r.len) : r.Paper := by
  obtain ⟨m,d,e⟩ := b.mate
  obtain ⟨i,j,v,q⟩ := t.both_visits c a (o.outlying t) w d
  exact v.use_opposite c t d b (Ne.symm e) (o.inside b z) q ih

theorem Residual.pressure (d : r.Residual) (t : r.Twig p)
    (a : r.dir p=true) (o : r.OuterStep p) (b : limb p x) :
    ¬r.LevelSpan (r.wind x) :=
  fun z => d.missing (t.flat_side d.toCore d.noOnly a o b z d.shorter)

#print axioms Residual.pressure
end Morgan.Bank.Road
