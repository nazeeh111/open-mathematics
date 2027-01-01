import RetainedLeaf

/-! Every interval between successive available cuts on a divided
list is a genuine physical subpath. Its initial sign is determined
by the position of any leaf of the induced forest. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {v : List Nat} {x p q : Nat}

/-- Number by original step indices. An interval terminates just after
its last retained step. The cut crossing the original end gives two
outer boundaries, not a subpath that wraps around. -/
structure DivisionBlock (r : Road) (v : List Nat) (i j : Nat) : Prop where
  left : i∈v
  right : j∈v
  order : i≤j
  start : r.FlatLower v i
  stop : r.FlatLower v (j+1)
  inner : ∀ k ∈ v, i<k → k≤j → ¬r.FlatLower v k

theorem DivisionBlock.full (a : r.DivisionBlock v i j) (d : r.BySplits x v)
    (c : r.Core) (l : i≤k) (u : k≤j) (s : r.straight k) : k∈v := by
  have n := (d.tour c).steps j a.right
  apply Classical.byContradiction
  intro no
  have ex : ∃ t, t∈v ∧ k<t := ⟨j,a.right,Nat.lt_of_le_of_ne u (fun h => no (h ▸ a.right))⟩
  obtain ⟨t,⟨b,w⟩,h⟩ := pick_first _ ex
  have m : t≤j := Nat.le_of_not_gt fun e =>
    h j e ⟨a.right,Nat.lt_of_le_of_ne u (fun z => no (z ▸ a.right))⟩
  apply a.inner t b (by omega) m
  apply (d.linked c).missing b (show r.Branch k from ⟨Nat.lt_of_le_of_lt u n.within,s⟩) w
  intro q f
  by_cases y : t≤q
  · exact .inr y
  have e : q≠k := by rintro rfl; exact no f
  have := h q (by omega)
  exact .inl (Nat.lt_of_not_ge fun g => this ⟨f,by omega⟩)

theorem DivisionBlock.lower (a : r.DivisionBlock v i j) (d : r.BySplits x v)
    (c : r.Core) (t : r.TipIn v p) :
    r.LowerBlock i j (r.lowerAt i p) (r.lowerAt (j+1) p) := by
  have h := d.tour c
  have b := h.steps j a.right
  exact ⟨a.order,b.within,(h.steps i a.left).pulse,b.pulse,
    fun k l u s => a.start k (a.full d c l u s) _ t.1,
    fun k l u s => a.stop k (a.full d c l u s) _ t.1⟩

theorem DivisionBlock.drop (a : r.DivisionBlock v i j) (d : r.Tour x v)
    (c : r.Core) (t : r.TipIn v p) :
    r.lowerAt (j+1) p = r.lowerAt i p - if i≤p ∧ p≤j then 1 else 0 := by
  rw [lowerAt,lowerAt,(t.fixed d c a.right).2,(t.fixed d c a.left).1]
  have := a.order
  split <;> split <;> split <;> omega

theorem DivisionBlock.leaves (a : r.DivisionBlock v i j) (d : r.Tour x v)
    (c : r.Core) (t : r.TipIn v p) (w : r.TipIn v q) :
    i≤p ∧ p≤j ↔ i≤q ∧ q≤j := by
  have h := a.drop d c t
  rw [a.stop _ t.1 _ w.1,a.start _ t.1 _ w.1,a.drop d c w] at h
  split at h <;> split at h <;> omega

theorem DivisionBlock.classify (a : r.DivisionBlock v i j) (d : r.BySplits x v)
    (c : r.Core) (t : r.TipIn v p) :
    (i≤p ∧ p≤j → (r.sectionAt i (j+1)).Active) ∧
    (¬(i≤p ∧ p≤j) → (r.sectionAt i (j+1)).otherSign.Active) := by
  have e := a.lower d c t
  rw [a.drop (d.tour c) c t] at e
  constructor
  · intro h
    rw [if_pos h] at e
    exact e.standard c.active
  intro h
  rw [if_neg h,Int.sub_zero] at e
  exact e.switched c.active

#print axioms DivisionBlock.full
#print axioms DivisionBlock.leaves
#print axioms DivisionBlock.classify

end Morgan.Bank.Road
