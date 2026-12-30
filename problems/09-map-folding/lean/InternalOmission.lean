import Chronological

/-! A shortest failure must omit a straight step strictly between its
least and greatest indices. Omitting only an initial and a final
piece never suffices. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v : List Nat} {x y : Nat}

theorem SplitFailure.not_full (h : r.SplitFailure x (i :: v ++ [j]))
    (d : r.Residual) : ¬r.AllSteps (i :: v ++ [j]) := by
  intro full
  have c := d.toCore
  have long : 2<(i :: v ++ [j]).length := by
    cases v with
    | nil =>
      obtain ⟨s,t,o,u,b,a,e,_⟩ := c.two_interior_cuts d.noOnly
      have y := full _ ⟨d.ends.1,d.first⟩
      have p := full _ ⟨(by omega : s<r.len),a⟩
      have q := full _ ⟨b,e⟩
      simp at y p q
      omega
    | cons a w => simp only [List.length_append,List.length_cons,List.length_nil]; omega
  obtain ⟨k,a,b⟩ := (h.blockedList c long).proper c long
  exact b (full _ a)

theorem SplitFailure.internal (h : r.SplitFailure x (i :: v ++ [j]))
    (d : r.Residual) (a : (i :: v ++ [j]).Pairwise (· < ·)) :
    ∃ k, i<k ∧ k<j ∧ r.straight k ∧ k∉i :: v ++ [j] := by
  apply Classical.byContradiction
  intro no
  have t := h.bySplits.tour d.toCore
  obtain ⟨w,b,e⟩ := t.interval a (fun k u y s =>
    Classical.byContradiction (fun f => no ⟨k,u,y,s,f⟩))
  have l := w.bound
  have short : j+1-i<r.len := by
    apply Classical.byContradiction
    intro z
    apply h.not_full d
    rw [← e,show i=0 by omega,show j+1=r.len by omega]
    exact fun _ f => f.in_full
  have f := (segment_selection (Nat.le_succ_of_le w.order)).mp (w.support d short b)
  exact h.fails (e ▸ f)

/-- The first retained step after any internal omission is a
second start in chronological order. -/
theorem SplitFailure.other (h : r.SplitFailure x (i :: v ++ [j]))
    (d : r.Residual) (a : (i :: v ++ [j]).Pairwise (· < ·)) :
    ∃ k q, i<k ∧ k<q ∧ q≤j ∧ r.straight k ∧ k∉i :: v ++ [j] ∧
      q∈i :: v ++ [j] ∧ r.FlatLower (i :: v ++ [j]) q ∧
      ∀ p ∈ i :: v ++ [j], p<k ∨ q≤p := by
  obtain ⟨k,b,l,s,n⟩ := h.internal d a
  let S := fun p => p∈i :: v ++ [j] ∧ k<p
  obtain ⟨q,⟨e,w⟩,m⟩ := pick_first S ⟨j,by simp,l⟩
  have u (p) (f : p∈i :: v ++ [j]) : p<k ∨ q≤p := by
    by_cases z : q≤p
    · exact .inr z
    have y : p≠k := fun t => n (t ▸ f)
    exact .inl (Nat.lt_of_not_ge (fun g => m p (by omega) ⟨f,by omega⟩))
  have r1 := (h.bySplits.tour d.toCore).bounds a
  have r2 := ((h.bySplits.tour d.toCore).steps j (by simp)).within
  exact ⟨k,q,b,w,(r1.2 _ e).2,s,n,e,(h.bySplits.linked d.toCore).missing e
    ⟨by omega,s⟩ w u,u⟩

theorem Residual.divided (d : r.Residual) :
    ∃ x i v j, r.SplitFailure x (i :: v ++ [j]) ∧
      (i :: v ++ [j]).Pairwise (· < ·) ∧
      ∃ k q, i<k ∧ k<q ∧ q≤j ∧ r.straight k ∧ k∉i :: v ++ [j] ∧
        q∈i :: v ++ [j] ∧ r.FlatLower (i :: v ++ [j]) q ∧
        ∀ p ∈ i :: v ++ [j], p<k ∨ q≤p := by
  obtain ⟨_,_,f⟩ := d.toCore.smallest_split d.missing
  obtain ⟨x,_,h,a,_⟩ := f.in_order d.toCore
  obtain ⟨i,v,j,rfl⟩ := h.shape d.toCore
  exact ⟨x,i,v,j,h,a,h.other d a⟩

#print axioms SplitFailure.internal
#print axioms Residual.divided

end Morgan.Bank.Road
