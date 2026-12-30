import TourSelection

/-! Local obstructions to a matching. Quantification is restricted to calls reached by genuine splits and deletions from the given core. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {v w l : List Nat} {x y : Nat}

def PrimitiveList (r : Road) (l : List Nat) :=
  r.IrreducibleReturn (retained l) l

/-- The initial cut need not itself survive a split. A restart always
uses a surviving step or the final step about to be deleted. -/
inductive Reached (r : Road) : Nat → List Nat → Prop where
  | start : Reached r 0 (r.pulseList 0 r.len)
  | left {x v w} : Reached r x (v++w) → v ≠ [] → w ≠ [] →
      r.Retrace (retained (v++w)) v → r.Retrace (retained (v++w)) w →
      Reached r x v
  | right {x v w} : Reached r x (v++w) → v ≠ [] → w ≠ [] →
      r.Retrace (retained (v++w)) v → r.Retrace (retained (v++w)) w →
      Reached r x w
  | turn {x i j v w y} : Reached r x (i :: (v ++ y :: w) ++ [j]) →
      r.PrimitiveList (i :: (v ++ y :: w) ++ [j]) → r.OrderedEnds i j →
      r.FlatLower (i :: (v ++ y :: w) ++ [j]) y → Reached r y ((y :: w) ++ v)
  | trim {x i j v} : Reached r x (i :: v ++ [j]) →
      r.PrimitiveList (i :: v ++ [j]) → r.OrderedEnds i j →
      r.FlatLower (i :: v ++ [j]) j → Reached r j v

theorem Reached.tour (a : r.Reached x l) (c : r.Core) : r.Tour x l := by
  induction a with
  | start => exact c.tour
  | left _ _ _ f g ih => exact (ih.cut f g).1
  | right _ _ _ f g ih => exact (ih.cut f g).2
  | turn _ h _ b ih => exact ih.restart h b
  | trim _ h _ b ih => exact ih.restart_last h b

structure ShortestBreak (r : Road) (x : Nat) (l : List Nat) : Prop where
  reached : r.Reached x l
  fails : ¬r.Selection l
  shorter : ∀ y v, v.length < l.length → r.Reached y v → r.Selection v

theorem Core.shortest_break (c : r.Core) (no : ¬r.Paper) :
    ∃ x l, r.ShortestBreak x l := by
  let F := fun n => ∃ x l, List.length l = n ∧ r.Reached x l ∧ ¬r.Selection l
  have e : ∃ n, F n := by
    refine ⟨_,0,_,rfl,.start,fun d => no (c.of_support ?_)⟩
    have h := d.segment (Nat.zero_le r.len) rfl
    simpa only [SegmentSupport,level,letters,show turn []=0 from rfl,
      Int.add_zero,Nat.sub_zero,word] using h
  obtain ⟨_,⟨x,l,rfl,a,b⟩,k⟩ := pick_first F e
  exact ⟨x,l,a,b,fun y v h r => Classical.byContradiction fun t =>
    k v.length h ⟨y,v,rfl,r,t⟩⟩

theorem ShortestBreak.primitive (d : r.ShortestBreak x l) (c : r.Core) :
    r.PrimitiveList l := by
  refine ⟨(d.reached.tour c).cancels,?_⟩
  rintro v w rfl f g
  by_cases a : v=[]
  · exact .inl a
  by_cases b : w=[]
  · exact .inr b
  have m := List.length_pos_iff.mpr a
  have n := List.length_pos_iff.mpr b
  exact False.elim (d.fails ((d.shorter x v (by rw [List.length_append]; omega) (.left d.reached a b f g)).join
    (d.shorter x w (by rw [List.length_append]; omega) (.right d.reached a b f g))))

theorem ShortestBreak.shape (d : r.ShortestBreak x l) (c : r.Core) :
    ∃ i v j, l = i :: v ++ [j] := by
  cases l with
  | nil => exact False.elim (d.fails .nil)
  | cons i w =>
    cases h : w.reverse with
    | nil =>
      have e : w=[] := by simpa using congrArg List.reverse h
      subst w
      exact False.elim (d.fails (.still ((d.reached.tour c).singleton c)))
    | cons j t =>
      have e : w=t.reverse++[j] := by simpa using congrArg List.reverse h
      exact ⟨i,t.reverse,j,congrArg (List.cons i) e⟩

theorem ShortestBreak.no_restart (d : r.ShortestBreak x (i :: v ++ [j])) (c : r.Core)
    (e : r.OrderedEnds i j) :
    v ≠ [] ∧ ∀ y, y ∈ v++[j] → ¬r.FlatLower (i :: v ++ [j]) y := by
  have b := d.primitive c
  have bad (z : r.Selection v) := d.fails (z.enclose e)
  constructor
  · rintro rfl
    exact bad .nil
  intro y s g
  rcases List.mem_append.mp s with h|h
  · obtain ⟨w,t,rfl⟩ := List.append_of_mem h
    have a := d.reached.turn b e g
    exact bad (d.shorter y _ (by simp; omega) a).rotate
  have u := List.mem_singleton.mp h
  subst y
  exact bad (d.shorter j _ (by simp; omega) (d.reached.trim b e g))

/-- In the original linear order a mixed pair must pass a single
signed count. A second available cut suffices for the recursion. -/
theorem Core.obstruction (c : r.Core) (d : ¬r.Paper) :
    ∃ x i v j, r.Reached x (i :: v ++ [j]) ∧ r.PrimitiveList (i :: v ++ [j]) ∧
      ((r.dir i ≠ r.dir j ∧ r.measured i j ≠ 0) ∨
       (v ≠ [] ∧ ∀ y, y ∈ v++[j] → ¬r.FlatLower (i :: v ++ [j]) y)) := by
  obtain ⟨x,l,h⟩ := c.shortest_break d
  obtain ⟨i,v,j,rfl⟩ := h.shape c
  have b := h.primitive c
  refine ⟨x,i,v,j,h.reached,b,?_⟩
  by_cases e : r.OrderedEnds i j
  · exact .inr (h.no_restart c e)
  rw [(h.reached.tour c).pair_test c b] at e
  exact .inl ⟨fun t => e (.inl t),fun t => e (.inr t)⟩

#print axioms Core.obstruction
end Morgan.Bank.Road
