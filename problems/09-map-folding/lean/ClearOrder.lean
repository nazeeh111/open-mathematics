import CloseEnd
import ReverseWall
import OutsideIn

/-! Remove end turns until both ends are rays, minimize, and restore.
No extra hypothesis on the end steps survives in the theorem. -/
namespace Ribbon

noncomputable section
open Classical
variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN} {s t : Bool}

variable {M P : SetN} {w' : Order} {K : Nat} {r u' : Bool}

variable {v : Order}

theorem old_inside (a : i≤n) (b : j≤n) (h : Legal (n+1) (added w v n)) (g : Legal n v) :
    encl (added w v n) i j ↔ encl v i j := by
  rw [←h.inside (Nat.le.step a) (Nat.le.step b) false,←g.inside a b false]
  unfold under
  rw [before a,before a,before b,old_mid]

theorem old_split (a : i<n) (b : j<n) (h : Legal (n+1) (added w v n)) (g : Legal n v) :
    split (added w v n) i j ↔ split v i j := by
  have x := Nat.le_of_lt a
  have y := Nat.le_of_lt b
  rw [split,split,spans,spans,old_inside x y h g,old_inside x b h g,old_inside a b h g,old_inside a y h g]

theorem end_of_shorter (h : Legal (n+1) w) (d : ¬ray w n)
    (s : Solved n w) : Solved (n+1) w := by
  obtain ⟨v,g,r,c⟩ := s
  have b := add_good h g d
  have f := add_same h g r d
  refine ⟨_,b,f,?_⟩
  intro p i j e z l u x y
  have m (k : Nat) (t : k<n+1) (a : ray (added w v n) k) : k<n := by
    have q := (f.ray h b t).mp a
    by_cases r : k=n
    · subst k;exact False.elim (d q)
    omega
  have w1 := m p e z
  have w2 := m i l (x.child z)
  have w3 := m j u (y.child z)
  rw [old_split w2 w3 b g,old_split w3 w2 b g]
  have z1 := (r.ray h.front g w1).mpr ((f.ray h b e).mp z)
  exact c _ _ _ w1 z1 w2 w3 ((old_split w1 w2 b g).mp x) ((old_split w1 w3 b g).mp y)

/-- Every legal order has one with the same local arrows and no fork. -/
theorem Legal.clear_order (h : Legal n w) : Solved n w := by
  induction n generalizing w with
  | zero => exact ⟨w,h,Same.refl ..,by intro i _ _ t;omega⟩
  | succ n ih =>
    by_cases d : ¬ray w n
    · exact end_of_shorter h d (ih h.front)
    by_cases y : ¬ray w 0
    · have a : ¬ray (Ribbon.mirror (n+1) w) n := by
        rw [mirror_sep (Nat.lt_succ_self n),flip,Nat.sub_self]
        exact y
      exact (end_of_shorter h.mirror a (ih h.mirror.front)).back h
    obtain ⟨v,g,m,f⟩ := h.best
    refine ⟨v,g,m,f.clear g ?_⟩
    intro p i j e t
    apply e.ray.mp
    rw [m.ray h g e.le]
    rcases t with t|t
    · subst i;rw [show edge 0 j=0 by unfold edge;omega]
      exact not_not.mp y
    subst i
    have := e.step
    rw [show edge (n+1) j=n by unfold edge;have := e.right;omega]
    exact not_not.mp d

#print axioms Legal.clear_order

end

end Ribbon
