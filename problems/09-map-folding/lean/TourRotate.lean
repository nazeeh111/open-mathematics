import ReturnTour

/-! Deleting inverse end steps and changing the starting cut. All comparisons remain in the original order of columns. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v w : List Nat} {S : Nat → Prop} {x y p : Nat}

theorem rotate_order (o : (v ++ y :: w).Pairwise (afterCut x)) :
    ((y :: w) ++ v).Pairwise (afterCut y) := by
  obtain ⟨a,b,c⟩ := List.pairwise_append.mp o
  obtain ⟨f,g⟩ := List.pairwise_cons.mp b
  have d (i : Nat) (l : i∈v) := c i l y (by simp)
  refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
  · refine List.pairwise_cons.mpr ⟨?_,?_⟩
    · intro k l
      have := f k l
      unfold afterCut at *
      omega
    apply g.imp_of_mem
    intro i j r s t
    have p := f i r
    have q := f j s
    unfold afterCut at *
    omega
  · apply a.imp_of_mem
    intro i j r s t
    have p := d i r
    have q := d j s
    unfold afterCut at *
    omega
  intro i l j m
  have p := c j m i l
  have q := d j m
  rcases List.mem_cons.mp l with rfl|u
  · unfold afterCut at *
    omega
  have t := f i u
  unfold afterCut at *
  omega

theorem Follows.rotate (f : r.Follows S x (v ++ y :: w) x) :
    r.Follows S y ((y :: w) ++ v) y := by
  obtain ⟨z,a,b⟩ := f.split
  exact (b.left b.1.symm).join (a.right b.1)

theorem Tour.rebase (d : r.Tour x (v ++ y :: w))
    (f : r.FlatLower (v ++ y :: w) y) : r.Tour y ((y :: w) ++ v) := by
  have h (k : Nat) (u : k∈(y :: w) ++ v) : k∈v ++ y :: w := by
    rw [List.mem_append] at u ⊢
    exact u.symm
  exact ⟨fun k u => d.steps k (h _ u),rotate_order d.order,d.path.rotate.restrict h,
    d.cancels.rotate.restrict h,f.subset h⟩

/-- An irreducible word can lose both end steps before restarting. -/
theorem Tour.peel (d : r.Tour x (i :: v ++ [j]))
    (h : r.IrreducibleReturn (retained (i :: v ++ [j])) (i :: v ++ [j])) :
    r.Follows (retained (i :: v ++ [j])) (i+1) v j ∧
    r.Agrees (retained (i :: v ++ [j])) (i+1) j := by
  obtain ⟨z,a,b⟩ := (show r.Follows (retained (i :: v ++ [j])) (i+1)
    (v++[j]) x from d.path.2).split
  have g := a.right b.1
  exact ⟨g,g.ends h.pair.2⟩

theorem Tour.restart (d : r.Tour x (i :: (v ++ y :: w) ++ [j]))
    (h : r.IrreducibleReturn (retained (i :: (v ++ y :: w) ++ [j]))
      (i :: (v ++ y :: w) ++ [j]))
    (b : r.FlatLower (i :: (v ++ y :: w) ++ [j]) y) :
    r.Tour y ((y :: w) ++ v) := by
  have g (k : Nat) (u : k ∈ (y :: w) ++ v) : k ∈ i :: (v ++ y :: w) ++ [j] := by
    have t : k ∈ v ++ y :: w := List.mem_append.mpr (List.mem_append.mp u).symm
    exact List.mem_append.mpr (.inl (List.mem_cons_of_mem _ t))
  obtain ⟨a,z⟩ := d.peel h
  have o := (List.pairwise_cons.mp (List.pairwise_append.mp d.order).1).2
  exact ⟨fun k u => d.steps k (g k u), rotate_order o,
    (a.right z.symm).rotate.restrict g,h.pair.2.rotate.restrict g,b.subset g⟩

theorem Tour.restart_last (d : r.Tour x (i :: v ++ [j]))
    (h : r.IrreducibleReturn (retained (i :: v ++ [j])) (i :: v ++ [j]))
    (b : r.FlatLower (i :: v ++ [j]) j) :
    r.Tour j v := by
  have g (k : Nat) (u : k∈v) : k∈i :: v ++ [j] := by simp [u]
  have o := (List.pairwise_cons.mp d.order).2
  have t := (List.pairwise_cons.mp (rotate_order (v:=v) (y:=j) (w:=[]) o)).2
  obtain ⟨a,z⟩ := d.peel h
  exact ⟨fun k u => d.steps k (g k u),t,(a.left z.symm).restrict g,
    h.pair.2.restrict g,b.subset g⟩

#print axioms Tour.restart
#print axioms Tour.restart_last
end Morgan.Bank.Road
