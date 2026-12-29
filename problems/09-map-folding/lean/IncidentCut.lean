import SplitObstruction

/-! An available cut at one end of a gap is available at the other. This includes a gap crossing the original end of the path. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v w : List Nat} {x y : Nat}

/-- Incidence is measured in the original path. Either arm can
supply the cut, even after the deletion of intervening steps. -/
def Incident (r : Road) (l : List Nat) (i : Nat) :=
  i∈l ∧ (r.FlatLower l i ∨ r.FlatLower l (i+1))

theorem Tour.start_on_first (d : r.Tour x (i :: l)) :
    r.FlatLower (i :: l) i := by
  intro j a k b
  have h (y) (e : y∈i :: l) : y=i ∨ afterCut x i y := by
    rcases List.mem_cons.mp e with t|t
    · exact .inl t
    exact .inr ((List.pairwise_cons.mp d.order).1 y t)
  have m := d.start j a k b
  have f := d.path.1 j a
  have g := d.path.1 k b
  have u := h j a
  have v := h k b
  unfold lowerAt at *
  unfold afterCut at u v
  split at m <;> split at m <;> split <;> split <;> omega

theorem Tour.start_on_last (d : r.Tour x (l ++ [i])) :
    r.FlatLower (l ++ [i]) (i+1) := by
  intro j a k b
  have h (y) (e : y∈l ++ [i]) : y=i ∨ afterCut x y i := by
    rcases List.mem_append.mp e with t|t
    · exact .inr ((List.pairwise_append.mp d.order).2.2 y t i (by simp))
    exact .inl (List.mem_singleton.mp t)
  obtain ⟨z,_,p⟩ := d.path.split
  have f : r.Agrees (retained (l ++ [i])) (i+1) x := p.2
  have m := d.start j a k b
  have q := f j a
  have g := f k b
  have u := h j a
  have v := h k b
  unfold lowerAt at *
  unfold afterCut at u v
  split at m <;> split at m <;> split <;> split <;> omega

theorem Tour.next_cut (d : r.Tour x (v ++ i :: j :: w))
    (u : r.FlatLower (v ++ i :: j :: w) (i+1)) :
    r.FlatLower (v ++ i :: j :: w) j := by
  obtain ⟨z,_,p⟩ := d.path.split
  have a := rotate_order (y:=i) d.order
  have f (k) (e : k ∈ v ++ i :: j :: w) :
      k=i ∨ k=j ∨ (afterCut i i k ∧ afterCut i j k) := by
    have s : k ∈ (i :: j :: w) ++ v := by
      rw [List.mem_append] at e ⊢
      exact e.symm
    have b := List.pairwise_cons.mp a
    rcases List.mem_cons.mp s with t|t
    · exact .inl t
    have m := b.1 k t
    rcases List.mem_cons.mp t with r|r
    · exact .inr (.inl r)
    exact .inr (.inr ⟨m,(List.pairwise_cons.mp b.2).1 k r⟩)
  have y := (List.pairwise_cons.mp a).1 j (by simp)
  intro k b t e
  have m := u k b t e
  have g := p.2.1 k b
  have h := p.2.1 t e
  have q := f k b
  have r1 := f t e
  unfold lowerAt at *
  unfold afterCut at q r1 y
  split at m <;> split at m <;> split <;> split <;> omega

#print axioms Tour.next_cut

end Morgan.Bank.Road
