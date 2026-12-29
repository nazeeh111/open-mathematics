import FullAscent

/-! The first division always exists. A later obstruction to the same ascent argument must involve a proper restriction. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l : List Nat} {x p : Nat}

/-- A split is tested before restricting either of its two
pieces. A rotation picks the first retained step at its cut. -/
def HasDivision (r : Road) (l : List Nat) :=
  ∃ v y w, l = v ++ y :: w ∧ r.FlatLower l y ∧
    ∃ a b, (y :: w) ++ v = a ++ b ∧
      r.Retrace (retained l) a ∧ r.Retrace (retained l) b ∧ a≠[] ∧ b≠[]

theorem Tour.blocks (d : r.Tour x l) (e : 2<l.length) (f : ¬r.HasDivision l) :
    r.BlockedList x l := by
  refine ⟨d,e,?_⟩
  rintro v y w rfl s
  refine ⟨(d.rebase s).cancels,?_⟩
  intro a b g h t
  by_cases n : a=[]
  · exact .inl n
  have u (k) (m : retained (v ++ y :: w) k) : retained ((y :: w) ++ v) k := by
    change k∈v ++ y :: w at m
    change k∈(y :: w) ++ v
    rw [List.mem_append] at m ⊢
    exact m.symm
  exact .inr (Classical.byContradiction (fun p =>
    f ⟨v,y,w,rfl,s,a,b,g,h.restrict u,t.restrict u,n,p⟩))

/-- In a full list of more than two straight steps some available
cut must split the word. This assertion is independent of the
existence of a weave. -/
theorem Tour.full_division (d : r.Tour x l) (c : r.Core)
    (e : 2<l.length) (f : r.AllSteps l) : r.HasDivision l := by
  apply Classical.byContradiction
  intro n
  obtain ⟨k,b,z⟩ := (d.blocks e n).proper c e
  exact z (f k b)

theorem Core.first_division (c : r.Core)
    (e : 2<(r.pulseList 0 r.len).length) :
    r.HasDivision (r.pulseList 0 r.len) := by
  apply c.tour.full_division c e
  intro k b
  simp [pulseList,List.mem_range',b.within,b.pulse]

/-- A longer failure after restriction necessarily loses an
incidence under passage to the nearest surviving ancestor. -/
theorem Core.missing_arm (c : r.Core) (d : ¬r.Paper) :
    (∃ x i j, r.BySplits x [i,j] ∧ r.PrimitiveList [i,j] ∧
      r.dir i ≠ r.dir j ∧ r.measured i j ≠ 0) ∨
    (∃ x l, r.BySplits x l ∧ r.BlockedList x l ∧
      (∃ k, r.Branch k ∧ k ∉ l) ∧
      (∃ q ∈ l, r.dir q=true) ∧
      ∃ i p, r.Incident l i ∧ r.Encloser l p i ∧ ¬r.Incident l p) := by
  obtain ⟨x,l,h⟩ := c.smallest_split d
  by_cases e : 2<l.length
  · have b := h.blockedList c e
    exact .inr ⟨x,l,h.bySplits,b,b.proper c e,h.positive,b.escape c e⟩
  obtain ⟨i,v,j,rfl⟩ := h.shape c
  have g : v=[] := by
    cases v with
    | nil => rfl
    | cons a w => simp at e
  subst v
  exact .inl ⟨x,i,j,h.bySplits,h.primitive c,h.pair c⟩

#print axioms Core.first_division
#print axioms Core.missing_arm
end Morgan.Bank.Road
