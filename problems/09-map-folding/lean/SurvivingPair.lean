import FlatArms

/-! The two neighbors of an available cut in a minimal failure. Their nearest retained enclosing step detects the matching page. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v w : List Nat} {x y p : Nat}

/-- No retained step occurs between the end and the start, even
if we crossed the original end of the path on the way. -/
def Together (l : List Nat) (i j : Nat) :=
  i ≠ j ∧ ∀ k ∈ l, (j<i → ¬(j<k ∧ k<i)) ∧ (i<j → i≤k ∧ k≤j)

theorem Tour.adjacent (d : r.Tour x (i :: v ++ [j])) :
    Together (i :: v ++ [j]) i j := by
  have o := d.boundary.2.2.1
  constructor
  · unfold afterCut at o
    omega
  intro k a
  have h : k=i ∨ afterCut x i k := by
    rcases List.mem_cons.mp a with t|t
    · exact .inl t
    exact .inr ((List.pairwise_cons.mp d.order).1 k t)
  have e : k=j ∨ afterCut x k j := by
    rcases List.mem_append.mp a with t|t
    · exact .inr ((List.pairwise_append.mp d.order).2.2 k t j (by simp))
    exact .inl (List.mem_singleton.mp t)
  unfold afterCut at o h e
  omega

structure AtCut (r : Road) (l : List Nat) (i j : Nat) : Prop where
  first : i∈l
  last : j∈l
  left : r.FlatLower l i
  right : r.FlatLower l (j+1)
  pair : r.Inverse (retained l) i j
  next : Together l i j

theorem AtCut.change (h : r.AtCut l i j) (m : ∀ k, k∈l ↔ k∈w) :
    r.AtCut w i j := by
  have f : ∀ k, k∈w → k∈l := fun k => (m k).mpr
  exact ⟨(m i).mp h.first,(m j).mp h.last,h.left.subset f,h.right.subset f,
    fun k a => h.pair k (f k a),h.next.1,fun k a => h.next.2 k (f k a)⟩

theorem BlockedList.atCut (d : r.BlockedList x (i :: v ++ [j])) :
    r.AtCut (i :: v ++ [j]) i j := by
  have h := d.tour
  exact ⟨by simp,by simp,h.start_on_first,h.start_on_last,
    (IrreducibleReturn.pair (d.primitive)).1,h.adjacent⟩

theorem BlockedList.around (d : r.BlockedList x l) (u : r.Incident l i) :
    ∃ j, r.AtCut l i j ∨ r.AtCut l j i := by
  obtain ⟨s,f⟩ := u
  obtain ⟨v,w,rfl⟩ := List.append_of_mem s
  rcases f with f|f
  · have a := d.rotate f
    obtain ⟨k,t,j,e⟩ := a.shape
    have h : r.AtCut ((i :: w) ++ v) k j := by
      rw [e] at a ⊢
      exact a.atCut
    have b : i=k := (List.cons.inj e).1
    subst k
    exact ⟨j,.inl (h.change (by intro x;rw [List.mem_append,List.mem_append];exact or_comm))⟩
  obtain ⟨z,a⟩ := d.finish_at f
  obtain ⟨j,t,k,e⟩ := a.shape
  have h : r.AtCut ((w ++ v) ++ [i]) j k := by
    rw [e] at a ⊢
    exact a.atCut
  have b : i=k := (List.append_inj' e rfl).2 |> List.singleton_inj.mp
  subst k
  refine ⟨j,.inr (h.change ?_)⟩
  intro x1
  simp only [List.mem_append,List.mem_singleton,List.mem_cons]
  simp [or_comm,or_left_comm,or_assoc]

theorem Active.passes (a : r.Active) (s : r.Branch p) (t : r.transit p i) :
    r.increment i p ≠ 0 := by
  have q := a.weighted_change s.within s.pulse i
  have h := nonzero_weight r i
  intro z
  unfold increment at z
  rw [subtree_on (.inr t),signal_on t,z,Int.mul_zero] at q
  split at q <;> omega

theorem Encloser.mate (t : r.Encloser l p i) (c : r.Core)
    (s : ∀ k, k∈l → r.Branch k) (b : j∈l) (m : i≠j)
    (e : r.Inverse (retained l) i j) :
    i%2=j%2 ∧ (r.dir j=true → p=j) := by
  by_cases g : p=j
  · exact ⟨t.2.1.1.symm.trans (congrArg (·%2) g),fun _ => g⟩
  have f : r.transit p j := by
    apply Classical.byContradiction
    intro y
    have z := free_increment c.active (s j b) y
    apply c.active.passes (s p t.1) t.2.1
    rw [e p t.1,z]
    simp [g]
  refine ⟨t.2.1.1.symm.trans f.1,?_⟩
  intro a
  have u := s j b
  have w := c.active.opposite_changes u.within u.pulse a (Ne.symm m) (e.symm _ b)
  exact False.elim (t.2.2 j b f w.1)

#print axioms BlockedList.around
#print axioms Encloser.mate

end Morgan.Bank.Road
