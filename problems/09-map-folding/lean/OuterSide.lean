import WiderBranch

/-! A negative step with only leaf children is outside all the
leaves. Its nonzero side lies strictly between leaves. A link leaving
that side must join two positive steps. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y h : Nat}

theorem Twig.outside_neg (t : r.Twig p) (c : r.Core) (s : r.dir p=false) :
    r.OuterStep p := by
  intro i j a b
  obtain ⟨m,l,h⟩ := t.some
  have u : i≠p := by rintro rfl;exact a.none _ l h
  have w : j≠p := by rintro rfl;exact b.none _ l h
  by_cases v : p<i
  · exact .inl v
  by_cases v1 : j<p
  · exact .inr v1
  have d := t.port c l h
  exact Bool.noConfusion ((c.inner_child a b (by omega : i<p) (by omega : p<j)
    t.pulse s l d.1).1.symm.trans d.2)

theorem Beyond.between (v : r.Beyond p h) (c : r.Core)
    (t : r.Twig p) (s : r.dir p=false) (l : h<r.len) :
    ∃ i j, r.Tip i ∧ r.Tip j ∧ i<h ∧ h<j := by
  obtain ⟨i,j,a,b,g,q,u,_⟩ := t.around_cut c (Nat.le_of_lt l) v.1
  have w : h≠j := by
    rintro rfl
    obtain ⟨m,f⟩ := t.far c
    exact f.edge c l u v
  have z (k : Nat) (d : k<r.len) (e : r.jump p k) : r.Tip k :=
    t.leaves _ d (e.resolve_left (fun h1 => Bool.noConfusion (s.symm.trans h1.2)))
  exact ⟨i,j,z _ (by omega) q,z _ g u,a,by omega⟩

theorem Beyond.outer_side (v : r.Beyond p h) (c : r.Core)
    (t : r.Twig p) (s : r.dir p=false) (l : h<r.len) (a : limb p x)
    (q : r.Beyond p k) (b : k<r.len) : k<x ↔ h<x := by
  obtain ⟨i,j,w,u,l1,u1⟩ := v.between c t s l
  obtain ⟨m,n,y,z,l2,u2⟩ := q.between c t s b
  have d := t.outside_neg c s
  have := d i n w z
  have := d m j y u
  unfold limb at a
  omega

theorem Escape.outer (e : r.Escape p h k) (c : r.Core) (t : r.Twig p)
    (s : r.dir p=false) : r.dir h=true ∧ r.dir k=true ∧
      ((p<k ∧ ∀ z, r.Tip z → k<z) ∨ (k<p ∧ ∀ z, r.Tip z → z<k)) := by
  have f : r.dir h=true := by
    cases z : r.dir h
    · exact Bool.noConfusion (s.symm.trans (e.negative t c z).1)
    rfl
  exact ⟨f,(e.positive t c f).2⟩

#print axioms Beyond.outer_side
#print axioms Escape.outer

end Morgan.Bank.Road
