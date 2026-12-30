import TraceGaps

/-! A shortest failed division would be primitive at every free cut.
All interrupted gaps remain free, including the original exterior. -/
namespace Morgan.Trace

open Morgan Morgan.Bank Morgan.Bank.Road

variable {r : Road} {i j k n x y p : Nat} {v w u l t : List Nat}


/-- Only lower returns may serve as new origins. On splitting, test
the primitive pieces on the old coordinates before restricting. -/
inductive Strict (r : Road) : Nat → List Nat → Prop where
  | start : Strict r 0 (r.pulseList 0 r.len)
  | move {x v w y} : Strict r x (v ++ y :: w) → Free r v (y :: w) →
      Strict r y ((y :: w) ++ v)
  | take {x v w} : Strict r x v → r.Piece (retained v) v w → w.length < v.length →
      Strict r x w

theorem Strict.divided (s : Strict r x v) (c : r.Core) : r.BySplits x v := by
  induction s with
  | start => exact .start
  | move _ h ih => exact ih.rotate (h.flat (ih.tour c))
  | take _ p t ih => exact .piece ih p t

theorem Strict.tour (s : Strict r x v) (c : r.Core) : r.Tour x v :=
  (s.divided c).tour c

theorem Strict.noJump (s : Strict r x v) (c : r.Core) : NoJump r v := by
  induction s with
  | start => exact noJump_start c
  | move a h ih => exact ih.rotate (a.tour c) c h
  | take a p _ ih => exact ih.piece (a.tour c) p

structure Shortest (r : Road) (x : Nat) (l : List Nat) : Prop where
  strict : Strict r x l
  fails : ¬r.Selection l
  shorter : ∀ y v, v.length < l.length → Strict r y v → r.Selection v

theorem smallest_strict (c : r.Core) (no : ¬r.Paper) :
    ∃ x l, Shortest r x l := by
  let F := fun n => ∃ x l, List.length l = n ∧ Strict r x l ∧ ¬r.Selection l
  have e : ∃ n, F n := by
    refine ⟨_,0,_,rfl,.start,fun d => no (c.of_support ?_)⟩
    have h := d.segment (Nat.zero_le r.len) rfl
    simpa only [SegmentSupport,level,letters,show turn []=0 from rfl,
      Int.add_zero,Nat.sub_zero,word] using h
  obtain ⟨_,⟨x,l,rfl,a,b⟩,k⟩ := pick_first F e
  exact ⟨x,l,a,b,fun y v h r => Classical.byContradiction fun t =>
    k v.length h ⟨y,v,rfl,r,t⟩⟩


theorem Shortest.rotate (a : Shortest r x (v ++ y :: w))
    (h : Free r v (y :: w)) : Shortest r y ((y :: w) ++ v) := by
  refine ⟨a.strict.move h,fun s => a.fails s.rotate,?_⟩
  intro z t e
  simp only [List.length_append] at e
  exact a.shorter z t (by rw [List.length_append];omega)

theorem Shortest.primitive (d : Shortest r x v) (c : r.Core) :
    r.PrimitiveList v := by
  have h := (d.strict.tour c).cancels
  apply Classical.byContradiction
  intro g
  apply d.fails
  apply h.pieces
  intro t w
  have ne : v ≠ t := by
    rintro rfl
    obtain ⟨_,_,_,_,_,b,_⟩ := w
    exact g b
  have e := w.short ne
  exact d.shorter x t e (.take d.strict w e)

theorem Shortest.positive (d : Shortest r x v) :
    ∃ i, i∈v ∧ r.dir i=true := by
  apply Classical.byContradiction
  intro no
  apply d.fails
  clear d
  induction v with
  | nil => exact .nil
  | cons i t ih =>
    have m : r.dir i=false := Bool.eq_false_iff.mpr (fun a => no ⟨i,by simp,a⟩)
    exact Selection.join (.still m) (ih (fun ⟨j,b,a⟩ => no ⟨j,by simp [b],a⟩))

theorem Shortest.in_order (d : Shortest r x l) (c : r.Core) :
    ∃ y v, Shortest r y v ∧ v.Pairwise (· < ·) ∧
      (∀ k, k∈l ↔ k∈v) := by
  obtain ⟨i,m,_⟩ := d.positive
  obtain ⟨k,u,h⟩ := pick_first (fun j => j∈l) ⟨i,m⟩
  have a (q) (e : q∈l) : k≤q := Nat.le_of_not_gt (fun t => h q t e)
  obtain ⟨v,w,rfl⟩ := List.append_of_mem u
  have f : Free r v (k::w) := by
    rcases d.strict.noJump c v k w rfl with z|⟨j,t,g⟩
    · exact z
    exact (Nat.not_lt_of_ge (a j t) g.1).elim
  have b := d.rotate f
  have same (j) : j∈v++k::w ↔ j∈(k::w)++v := by
    rw [List.mem_append,List.mem_append]
    exact or_comm
  refine ⟨k,_,b,?_,same⟩
  apply (b.strict.tour c).order.imp_of_mem
  intro p q t s z
  have := a p ((same p).mpr t)
  have := a q ((same q).mpr s)
  unfold afterCut at z
  omega


#print axioms Strict.noJump
#print axioms smallest_strict
#print axioms Shortest.primitive
#print axioms Shortest.in_order

end Morgan.Trace
