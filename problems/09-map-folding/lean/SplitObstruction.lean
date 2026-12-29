import SplitWalk

/-! Any failure of the strict splitting procedure survives every available rotation, or already occurs on a pair. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {v w l : List Nat} {x y : Nat}

theorem SplitFailure.shape (d : r.SplitFailure x l) (c : r.Core) :
    ∃ i v j, l = i :: v ++ [j] := by
  cases l with
  | nil => exact False.elim (d.fails .nil)
  | cons i w =>
    cases h : w.reverse with
    | nil =>
      have e : w=[] := by simpa using congrArg List.reverse h
      subst w
      exact False.elim (d.fails (.still ((d.bySplits.tour c).singleton c)))
    | cons j t =>
      have e : w=t.reverse++[j] := by simpa using congrArg List.reverse h
      exact ⟨i,t.reverse,j,congrArg (List.cons i) e⟩


/-- A circular list that does not split, even if we choose the
starting point again. All tests use the same retained coordinates. -/
def Unsplit (r : Road) (l : List Nat) :=
  ∀ u y w, l = u ++ y :: w → r.FlatLower l y → r.PrimitiveList ((y :: w) ++ u)

theorem SplitFailure.unsplit (d : r.SplitFailure x l) (c : r.Core) :
    r.Unsplit l := by
  rintro u y w rfl f
  exact (d.rotate f).primitive c

theorem SplitFailure.pair (d : r.SplitFailure x [i,j]) (c : r.Core) :
    r.dir i ≠ r.dir j ∧ r.measured i j ≠ 0 := by
  have m : ¬r.OrderedEnds i j := by
    intro h
    have b : r.Selection [] := .nil
    exact d.fails (b.enclose h)
  rw [(d.bySplits.tour c).pair_test (i:=i) (j:=j) (v:=[]) c (d.primitive c)] at m
  exact ⟨fun a => m (.inl a),fun b => m (.inr b)⟩

theorem Core.split_obstruction (c : r.Core) (d : ¬r.Paper) :
    ∃ x i v j, r.BySplits x (i :: v ++ [j]) ∧ r.Unsplit (i :: v ++ [j]) ∧
      r.PrimitiveList (i :: v ++ [j]) ∧ (∃ p ∈ i :: v ++ [j], r.dir p=true) ∧
      (v ≠ [] ∨ (r.dir i ≠ r.dir j ∧ r.measured i j ≠ 0)) := by
  obtain ⟨x,l,h⟩ := c.smallest_split d
  obtain ⟨i,v,j,rfl⟩ := h.shape c
  refine ⟨x,i,v,j,h.bySplits,h.unsplit c,h.primitive c,h.positive,?_⟩
  by_cases eq : v=[]
  · subst v
    exact .inr (h.pair c)
  exact .inl eq

#print axioms Core.split_obstruction

end Morgan.Bank.Road
