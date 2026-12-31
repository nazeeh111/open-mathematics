import ReadSelection

/-! The least surviving index is always an allowed starting point.
A shortest obstruction can therefore be read in the original order. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v w : List Nat} {x y : Nat}

theorem SplitFailure.in_order (d : r.SplitFailure x l) (c : r.Core) :
    ∃ y v, r.SplitFailure y v ∧ v.Pairwise (· < ·) ∧
      (∀ k, k∈l ↔ k∈v) := by
  obtain ⟨i,m,_⟩ := d.positive
  obtain ⟨k,u,h⟩ := pick_first (fun j => j∈l) ⟨i,m⟩
  have a (q) (e : q∈l) : k≤q := Nat.le_of_not_gt (fun t => h q t e)
  have f := (d.bySplits.linked c).least u a
  obtain ⟨v,w,rfl⟩ := List.append_of_mem u
  have b := d.rotate f
  have same (j) : j∈v++k::w ↔ j∈(k::w)++v := by
    rw [List.mem_append,List.mem_append]
    exact or_comm
  refine ⟨k,_,b,?_,same⟩
  apply (b.bySplits.tour c).order.imp_of_mem
  intro p q t s z
  have := a p ((same p).mpr t)
  have := a q ((same q).mpr s)
  unfold afterCut at z
  omega

theorem pulseList.mem (r : Road) (o : x≤y) :
    i∈r.pulseList x y ↔ x≤i ∧ i<y ∧ r.straight i := by
  simp [pulseList,List.mem_range']
  constructor
  · rintro ⟨⟨k,l,m⟩,t⟩
    exact ⟨by omega,by omega,t⟩
  rintro ⟨l,m,t⟩
  exact ⟨⟨i-x,by omega,by omega⟩,t⟩

private theorem increasing_same (a : v.Pairwise (· < ·)) (b : w.Pairwise (· < ·))
    (h : ∀ k, k∈v ↔ k∈w) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons i _ => have := h i; simp at this
  | cons i v ih =>
    cases w with
    | nil => have := h i; simp at this
    | cons j w =>
      obtain ⟨f,g⟩ := List.pairwise_cons.mp a
      obtain ⟨m,n⟩ := List.pairwise_cons.mp b
      have e : i=j := by
        rcases List.mem_cons.mp ((h i).mp (by simp)) with z|z
        · exact z
        have := m i z
        rcases List.mem_cons.mp ((h j).mpr (by simp)) with t|t
        · omega
        have := f j t
        omega
      subst j
      refine congrArg (List.cons i) (ih g n ?_)
      intro k
      by_cases t : k=i
      · subst k
        exact iff_of_false (fun d => Nat.lt_irrefl _ (f _ d)) (fun d => Nat.lt_irrefl _ (m _ d))
      simpa [t] using h k

theorem Tour.bounds (d : r.Tour x (i::v++[j]))
    (a : (i::v++[j]).Pairwise (· < ·)) :
    i<j ∧ ∀ k ∈ i::v++[j], i≤k ∧ k≤j := by
  have z := (List.pairwise_append.mp a).2.2
  refine ⟨z i (by simp) j (by simp),?_⟩
  intro k m
  constructor
  · rcases List.mem_cons.mp m with rfl|e
    · exact Nat.le_refl _
    exact Nat.le_of_lt ((List.pairwise_cons.mp a).1 k e)
  rcases List.mem_append.mp m with e|e
  · exact Nat.le_of_lt (z k e j (by simp))
  exact Nat.le_of_eq (List.mem_singleton.mp e)

/-- With no internal omissions the induced subproblem is a window,
and its boundary vector is constant on that window. -/
theorem Tour.interval (d : r.Tour x (i::v++[j]))
    (a : (i::v++[j]).Pairwise (· < ·))
    (f : ∀ k, i<k → k<j → r.straight k → k∈i::v++[j]) :
    r.Window i j ∧ r.ConstantAt i j i ∧ r.pulseList i (j+1)=i::v++[j] := by
  obtain ⟨b,q,_,e⟩ := d.boundary
  obtain ⟨o,t⟩ := d.bounds a
  have m (k) (u : i≤k) (p : k≤j) (h : r.straight k) : k∈i::v++[j] := by
    by_cases z : i=k ∨ j=k
    · rcases z with rfl|rfl <;> simp
    exact f k (by omega) (by omega) h
  refine ⟨⟨Nat.le_of_lt o,q.within,b.pulse,q.pulse,fun k u p h => e _ (m k u p h)⟩,?_,?_⟩
  · intro k u p h
    have w := d.start_on_first k (m k u p h) i (by simp)
    simpa [lowerAt,Nat.not_lt_of_ge u] using w
  apply increasing_same _ a
  · intro k
    rw [pulseList.mem r (by omega : i≤j+1)]
    exact ⟨fun z => m k z.1 (by omega) z.2.2,
      fun z => ⟨(t k z).1,Nat.lt_succ_of_le (t k z).2,(d.steps k z).pulse⟩⟩
  unfold pulseList
  exact List.Pairwise.filter _ (List.pairwise_lt_range' 1)

#print axioms SplitFailure.in_order
#print axioms Tour.interval

end Morgan.Bank.Road
