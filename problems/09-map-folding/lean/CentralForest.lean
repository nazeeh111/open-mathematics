import CentralPath

/-! Consider the forest obtained by keeping only positive steps
between leaves. A retained step has one first retained descendant
on any downward path that reaches another such step. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q h x y m : Nat}

def NextCentral (r : Road) (p q : Nat) :=
  r.Central q ∧ r.transit p q ∧
    ∀ h, r.Central h → r.transit p h → ¬r.transit h q

theorem touch.compose (a : r.touch p h) (b : r.touch h k) : r.touch p k := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact .inr a
  exact .inr (a.trans b)

theorem NextCentral.unique (d : r.NextCentral p h) (f : r.NextCentral p q)
    (c : r.Core) (b : k<r.len) (w : r.touch h k) (z : r.touch q k) : h=q := by
  apply Classical.byContradiction
  intro ne
  rcases w with rfl|w
  · exact d.2.2 _ f.1 f.2.1 (z.resolve_left (Ne.symm ne))
  rcases z with rfl|z
  · exact f.2.2 _ d.1 d.2.1 w
  rcases c.good.forest d.1.within f.1.within b d.1.pulse f.1.pulse w z ne with g|g
  · exact f.2.2 _ d.1 d.2.1 g
  exact d.2.2 _ f.1 f.2.1 g

theorem first_central (c : r.Core)
    (z : ∃ q, r.Central q ∧ r.transit p q ∧ r.touch q k) :
    ∃ q, r.NextCentral p q ∧ r.touch q k := by
  obtain ⟨q,d,b,w⟩ := z
  have l := c.good.smaller_span d.within b
  generalize e : r.spanSize p-r.spanSize q=n
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    by_cases y : ∃ h, r.Central h ∧ r.transit p h ∧ r.transit h q
    · obtain ⟨h,t,u,v⟩ := y
      have s := c.good.smaller_span d.within v
      have f := c.good.smaller_span t.within u
      exact ih _ (by omega : r.spanSize p-r.spanSize h<n) (q:=h) t u
        (touch.compose (.inr v) w) f rfl
    exact ⟨_,⟨d,b,fun _ z1 z2 z3 => y ⟨_,z1,z2,z3⟩⟩,w⟩

#print axioms NextCentral.unique
#print axioms first_central

end Morgan.Bank.Road
