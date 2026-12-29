import ReturnFactor

/-! Only splits at available cuts are allowed. Choose a primitive piece using the parent coordinates, then restrict to the selected piece. A child can acquire new cuts. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v w t : List Nat} {x y : Nat}

inductive BySplits (r : Road) : Nat → List Nat → Prop where
  | start : BySplits r 0 (r.pulseList 0 r.len)
  | rotate {x v w y} : BySplits r x (v ++ y :: w) → r.FlatLower (v ++ y :: w) y →
      BySplits r y ((y :: w) ++ v)
  | piece {x v w} : BySplits r x v → r.Piece (retained v) v w → w.length < v.length →
      BySplits r x w

theorem BySplits.tour (a : r.BySplits x v) (c : r.Core) : r.Tour x v := by
  induction a with
  | start => exact c.tour
  | rotate _ f ih => exact ih.rebase f
  | piece _ p _ ih => exact p.tour ih

structure SplitFailure (r : Road) (x : Nat) (l : List Nat) : Prop where
  bySplits : r.BySplits x l
  fails : ¬r.Selection l
  shorter : ∀ y v, v.length < l.length → r.BySplits y v → r.Selection v

theorem Core.smallest_split (c : r.Core) (no : ¬r.Paper) :
    ∃ x l, r.SplitFailure x l := by
  let F := fun n => ∃ x l, List.length l = n ∧ r.BySplits x l ∧ ¬r.Selection l
  have e : ∃ n, F n := by
    refine ⟨_,0,_,rfl,.start,fun d => no (c.of_support ?_)⟩
    have h := d.segment (Nat.zero_le r.len) rfl
    simpa only [SegmentSupport,level,letters,show turn []=0 from rfl,
      Int.add_zero,Nat.sub_zero,word] using h
  obtain ⟨_,⟨x,l,rfl,a,b⟩,k⟩ := pick_first F e
  exact ⟨x,l,a,b,fun y v h r => Classical.byContradiction fun t =>
    k v.length h ⟨y,v,rfl,r,t⟩⟩


theorem SplitFailure.rotate (a : r.SplitFailure x (v ++ y :: w))
    (h : r.FlatLower (v ++ y :: w) y) : r.SplitFailure y ((y :: w) ++ v) := by
  refine ⟨a.bySplits.rotate h,fun s => a.fails s.rotate,?_⟩
  intro z t e
  simp only [List.length_append] at e
  exact a.shorter z t (by rw [List.length_append];omega)

theorem SplitFailure.primitive (d : r.SplitFailure x v) (c : r.Core) :
    r.PrimitiveList v := by
  have h := (d.bySplits.tour c).cancels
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
  exact d.shorter x t e (.piece d.bySplits w e)

theorem SplitFailure.positive (d : r.SplitFailure x v) :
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

#print axioms SplitFailure.primitive
#print axioms SplitFailure.rotate

end Morgan.Bank.Road
