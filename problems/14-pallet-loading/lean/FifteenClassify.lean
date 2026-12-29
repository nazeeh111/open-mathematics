import FifteenCount
import FifteenGrow
import ProfileSeven

/-! Combine the profile classification, its counts and the transport
to larger integer lengths. This includes a check on the smallest
scaled example with a split requiring a non-guillotine layout. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open Progression AxisChange

variable {W H a b A B g d n q j k l : ℕ} {f : ℕ → ℕ}

/-- Entries are ordered by the vertical count modulo ten. A positive
number of complete blocks gives the same packing deficits as q=1. -/
theorem table :
    (List.range 10).map debt=[0,2,3,3,5,5,6,8,8,9] ∧
    (List.range 10).map (pack_debt 0)=[0,2,3,4,5,6,6,8,8,9] ∧
    (List.range 10).map (pack_debt 1)=[0,2,3,4,5,5,6,8,8,9] ∧
    (List.range 10).map cut_debt=[0,2,3,4,5,6,6,8,8,9] ∧
    (∀ q j, 0<q → pack_debt q j=pack_debt 1 j) := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro q j h
  simp [pack_debt,h.ne']

/-- On the three supported remainders every feasible split also
has a guillotine dissection. -/
theorem supported_cut (ha : 0<a) (ab : a≤b) (wide : b≤W)
    (fit : FitsInto W b a (W/b*(W/a)) (W/a) (W/b))
    (rem : Supported (W/b) (W/a)) :
    RealSplit W H a b k l ↔ Guillotine W H a b k l := by
  refine ⟨fun p => ?_,Guillotine.sound⟩
  obtain ⟨c,_,layout⟩ := (seven ha ab wide fit rem).mp p
  exact guillotine_grid.mpr ⟨c,layout⟩

/-- At the optimum there is no remainder restriction. -/
theorem optimal_cut {p r : ℕ} (w : Width W a b g p r) (t : k+l=g*wall H b a r p) :
    RealSplit W H a b k l ↔ Guillotine W H a b k l := by
  obtain ⟨_,_,_,face⟩ := face_exists w.ha w.hb w.hp w.cop H
  have h := w.classification face t
  exact ⟨fun z => guillotine_grid.mpr ⟨4,h.2.1.mpr (h.2.2.mp z)⟩,Guillotine.sound⟩

theorem Stretch.packs (s : Stretch a b A B f) (p : RealPacks W H a b n) :
    RealPacks (f W) (f H) A B n := by
  obtain ⟨o,x,y,inside,apart⟩ := original.mp p
  apply original.mpr
  refine ⟨o,f ∘ x,f ∘ y,fun i =>
    ⟨s.segment (inside i).1,s.swap.segment (inside i).2⟩,?_⟩
  intro i j ne
  rcases apart i j ne with h|h|h|h
  · exact Or.inl (s.segment h)
  · exact Or.inr (Or.inl (s.segment h))
  · exact Or.inr (Or.inr (Or.inl (s.swap.segment h)))
  · exact Or.inr (Or.inr (Or.inr (s.swap.segment h)))

theorem larger_count (hg : 0<g) (hd : 3*g<d) (n : ℕ) :
    RealPacks (15*g*d+3*g) (13*d+2) (3*d) (5*d+1) n ↔ n≤13*g := by
  have w : up d (15*g)=15*g*d+3*g := by unfold up; omega
  have h : up d 13=13*d+2 := rfl
  rw [← w,← h,← exact_count hg n]
  refine ⟨fun p => ?_,(outward d).packs⟩
  have small := (inward (by omega : 0<d)).packs p
  rwa [undo (by omega : 15*g/5<d),undo (by omega : 13/5<d)] at small

theorem larger_splits (hg : 0<g) (hd : 3*g<d) (hj : j<10) :
    let W := 15*g*d+3*g
    let H := 13*d+2
    let a := 3*d
    let b := 5*d+1
    let l := 10*q+j
    ((RealTable W H a b k l ∧ RealTable W H b a l k) ↔
      l≤10*g ∧ k+9*q+debt j≤12*g) ∧
    (RealSplit W H a b k l ↔ l≤10*g ∧ k+9*q+pack_debt q j≤12*g) ∧
    (Guillotine W H a b k l ↔ l≤10*g ∧ k+9*q+cut_debt j≤12*g) := by
  obtain ⟨t,p,u⟩ := scaling (k:=k) (l:=10*q+j) hg hd
  exact ⟨t.trans (sampled hg hj),p.trans (packing hg hj),u.trans (guillotine hg hj)⟩

theorem larger_forced (hg : 0<g) (hd : 3*g<d) :
    let W := 15*g*d+3*g
    let H := 13*d+2
    let a := 3*d
    let b := 5*d+1
    ((k,l) ∈ crossings g ↔ RealSplit W H a b k l ∧ ¬Guillotine W H a b k l) ∧
    ((k,l) ∈ crossings g → ∃ z : Fin 8 → Block, Layout W H a b k l z) := by
  obtain ⟨_,p,u⟩ := scaling (k:=k) (l:=l) hg hd
  constructor
  · exact (crossings_iff hg).trans (and_congr p.symm (not_congr u.symm))
  · intro h
    obtain ⟨pack,no⟩ := (crossings_iff hg).mp h
    obtain ⟨_,z⟩ := every_forced_has_eight hg pack no
    exact scaled_grids d z

theorem larger_errors (hg : 0<g) (hd : 3*g<d) :
    let W := 15*g*d+3*g
    let H := 13*d+2
    let a := 3*d
    let b := 5*d+1
    (k,l) ∈ errors g ↔
    (RealTable W H a b k l ∧ RealTable W H b a l k) ∧ ¬RealSplit W H a b k l := by
  obtain ⟨t,p,_⟩ := scaling (k:=k) (l:=l) hg hd
  exact (errors_iff hg).trans (and_congr t.symm (not_congr p.symm))

theorem larger_example :
    RealSplit 216 93 21 36 10 15 ∧ ¬Guillotine 216 93 21 36 10 15 ∧
      ∃ z : Fin 8 → Block, Layout 216 93 21 36 10 15 z := by
  have p := larger_forced (g:=2) (d:=7) (k:=10) (l:=15) (by decide) (by decide)
  have h : (10,15) ∈ crossings 2 := by decide
  exact ⟨(p.1.mp h).1,(p.1.mp h).2,p.2 h⟩

#print axioms table
#print axioms supported_cut
#print axioms optimal_cut
#print axioms larger_count
#print axioms larger_splits
#print axioms larger_forced
#print axioms larger_errors
#print axioms larger_example
end PalletLoading.Support.Sampling.Profile.Fifteen
