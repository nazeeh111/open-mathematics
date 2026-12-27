import PathChange

/-! A positive child at entry must share the interval between leaves with the chosen parent. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y u v : Nat}

theorem Entry.positive (d : r.Entry p j i) (t : r.Twig p) (c : r.Core)
    (h : r.dir i=true) :
    r.dir p=true ∧ i≠p ∧ ∀ z, r.Tip z → (z<p ↔ z<i) := by
  have negtip : ¬r.Tip i := fun t => Bool.noConfusion (h.symm.trans (t.ground c.active).1)
  obtain ⟨u,v,a,b,m,e,f,w⟩ := t.around_cut c (Nat.le_of_lt d.lower) d.ends.1
  have vu : i<v := by
    by_cases q : i=v
    · subst v
      rcases f with ⟨rfl,_⟩|g
      · exact (t.not_beyond c d.ends).elim
      exact (negtip (t.leaves _ m g)).elim
    omega
  have at_cut (y : Nat) (l : u<y) (o : y≤v) : r.wind y p≠0 := by
    have E (z : Nat) (l1 : u<z) (m1 : z≤v) :
        r.wind (u+1) p=r.wind z p :=
      t.still c l1 (fun k b1 b2 => w k b1 (by omega))
    rw [← E _ l o,E _ a b]
    exact d.ends.1
  have no (k n : Nat) (s : r.Tip k) (s' : r.Tip n)
      (l : u≤k) (l1 : k<i) (o1 : i<n) (o : n≤v) : False := by
    obtain ⟨_,lo,hi⟩ := c.inner_positive s s' l1 o1 h d.upper d.step d.child
    exact d.starts ⟨at_cut _ (by omega) (by omega),at_cut _ (by omega) (by omega)⟩
  rcases e with ⟨ep,y⟩|g
  · subst u
    have r1 := f.resolve_left (by rintro ⟨h1,_⟩; omega)
    have z := t.leaves _ m r1
    refine ⟨y,by omega,?_⟩
    intro k s
    have r2 : k<i → k<p := by
      intro b1
      exact Nat.lt_of_not_ge fun m1 => no k v s z m1 b1 vu (Nat.le_refl v)
    exact ⟨fun b1 => by omega,r2⟩
  have z := t.leaves u (by omega) g
  rcases f with ⟨ep,y⟩|g1
  · subst v
    refine ⟨y,by omega,?_⟩
    intro k s
    have r2 : k<p → k<i := by
      intro b1
      have ne : i≠k := by rintro rfl; exact negtip s
      exact Nat.lt_of_not_ge fun m1 => no u k z s (Nat.le_refl u) a (by omega) (by omega)
    exact ⟨r2,fun b1 => by omega⟩
  exact (no u v z (t.leaves v m g1) (Nat.le_refl _) a vu (Nat.le_refl _)).elim


#print axioms Entry.positive

end Morgan.Bank.Road
