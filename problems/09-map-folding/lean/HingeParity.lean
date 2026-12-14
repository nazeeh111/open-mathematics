import PieceParity

/-! The two rows of an elementary square. A directed top hinge
and the hinge below it point the same way exactly when the two
downward arrow bits disagree. -/
namespace ThreeRows.BlockParity
open Columns Lift Shape Transmission

variable {f : Program} {x y : Cell} {r p s i : Nat}

def below (f : Program) (x : Cell) := {x with a := x.a + widthAt f x.s x.i}

def southOf (f : Program) (r : Nat) (x : Cell) : Bool :=
  direction f x (below f x) (2+r)

theorem at_front (f : Program) (s i : Nat) (hr : r < 2) :
    southOf f r (F f s i r) = (style f s == up) := by
  simpa only [southOf,direction,below,F,if_true,southBit] using
    ((checked f s i).2 r hr).1

theorem at_back (f : Program) (s i : Nat) (hr : r < 2) :
    southOf f r (B f s i r) = (style f s != down) := by
  simpa only [southOf,direction,below,B,if_true,southBit] using
    ((checked f s i).2 r hr).2

theorem at_end (f : Program) (d : Bool) (i : Nat) (hr : r < 2) :
    southOf f r (endCell f d i r) = d := by
  cases d <;> simp [endCell,at_front _ _ _ hr,at_back _ _ _ hr,first_up,last_down]

theorem below_site (f : Program) (i s c r : Nat) :
    below f (site f i s r c) = site f i s (r+1) c := by
  simp [below,site,Nat.succ_mul,Nat.add_right_comm]

theorem below_local (r : Nat) {k : Nat} (hk : k < columns f) :
    below f (localCell f r k) = localCell f (r+1) k := by
  obtain ⟨i,s,c,hi,hs,hc,rfl⟩ := any_column hk
  rw [local_full hi hs hc,local_full hi hs hc,below_site]

private theorem below_end (f : Program) (d : Bool) (i r : Nat) :
    below f (endCell f d i r) = endCell f d i (r+1) := by
  cases d <;> simp [below,endCell,F,B,Nat.succ_mul,Nat.add_right_comm]

private theorem swap_pass (f : Program) (i r : Nat) :
    lowPass f i (r+1) = highPass f i r ∧ highPass f i (r+1) = lowPass f i r := by
  have m : mirrorRow (i%2 == 1) (r+1) = !mirrorRow (i%2 == 1) r := by
    unfold mirrorRow
    have p : r%2 = 0 ∨ r%2 = 1 := by omega
    have h : (r+1)%2 = 1-r%2 := by omega
    cases i%2 == 1 <;> rcases p with p|p <;> simp [h,p]
  simp only [lowPass,highPass,m]
  cases mirrorRow (i%2 == 1) r <;> simp

theorem directed (h : Hinge f x y p) (hp : p < 2)
    (hr : r < 2) (eq : row f x = r) :
    (direction f (below f x) (below f y) p = true ↔ southOf f r x ≠ southOf f r y) := by
  cases h with
  | @piece s i hs hi e he =>
    change e.a / widthAt f s i = r at eq
    have g := (checked f s i).1 e he hp (eq.symm ▸ hr)
    rw [eq] at g
    simpa only [southOf,direction,below,if_true,decide_eq_true_eq,southBit] using g
  | @cut s i t hs hi ht =>
    have pos := width_pos f s i
    have tr : t = r :=
      (row_site (f := f) (s := s) (i := i) (c := widthAt f s i-1) (by omega) t).symm.trans eq
    subst t
    rw [at_back _ _ _ hr,at_front _ _ _ hr]
    have adj := consecutive hs
    simp only [direction,below,B,F,if_true,show s ≠ s + 1 by omega,if_false,
      decide_eq_true_eq,Nat.lt_succ_self,true_iff]
    cases hx : style f s <;> cases hy : style f (s+1) <;> simp [hx,hy] at adj ⊢ <;> decide
  | @turn i t hi ht =>
    rw [end_row] at eq
    subst t
    rw [at_end _ _ _ hr,at_end _ _ _ hr,below_end,below_end]
    have g := (orients (Hinge.turn hi (show r+1 < 3 by omega))).2
    rw [(swap_pass f i r).1,(swap_pass f i r).2] at g
    simp [g]

end ThreeRows.BlockParity
