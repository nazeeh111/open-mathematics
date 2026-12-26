import Excursion
import BranchChoice

/-! A necessary obstruction in any smallest failure. The additional
child in a failure must occur on an excursion missing the parent. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p : Nat}

/-- The excursion using the parent may have a nonleaf endpoint. -/
def PairedLeaves (r : Road) (p : Nat) :=
  ∀ i j, r.Excursion p i j → p≠i → p≠j → r.Tip i ∧ r.Tip j

theorem Isolated.solve (f : r.Isolated p) (c : r.Core)
    (h : r.PairedLeaves p) (ih : ActiveBefore r.len) : r.Paper := by
  obtain ⟨m,t⟩ := f.toFan.outer c
  apply Selected.solve (p:=p) (m:=m) _ c ih
  refine ⟨f.toFan,t.arm,?_⟩
  intro k l v
  obtain ⟨i,j,a,d,e⟩ := f.cover c t l v
  refine ⟨i,j,a,d,?_⟩
  intro w
  obtain ⟨b,u⟩ := h i j e w.into.diff w.out.diff
  exact ⟨w,e.enter.resolve_left w.into.diff,e.leave.resolve_left w.out.diff,b,u,e.quiet f⟩

theorem Latest.failure (f : r.Latest p k) (c : r.Core)
    (ih : ActiveBefore r.len) (h : ¬r.Paper) :
    ∃ i j, r.Excursion p i j ∧ r.Direct p i ∧ r.Direct p j ∧
      r.negativeGap i j ∧ (¬r.Tip i ∨ ¬r.Tip j) := by
  apply Classical.byContradiction
  intro v
  apply h
  apply (f.isolated c).solve c _ ih
  intro i j b u w
  have e := b.enter.resolve_left u
  have d := b.leave.resolve_left w
  have q := b.quiet (f.isolated c)
  constructor
  · exact Classical.byContradiction fun z => v ⟨_,_,b,e,d,q,.inl z⟩
  exact Classical.byContradiction fun z => v ⟨_,_,b,e,d,q,.inr z⟩

#print axioms Isolated.solve
#print axioms Latest.failure
end Morgan.Bank.Road
