import Thin

/-! The four corners of every legal square are carried to the corners
    of its panel by one vertex map. A reversal of either parameter only
    changes which corner is first. -/
namespace Nets.Thin

def unit (u : Bool) : Nat := if u then 1 else 0

def step (a i : Nat) (u : Bool) := if u then
    if i+1 = 2*a then 0 else i+1
  else i

def frontCoord (a i : Nat) (u : Bool) :=
  (i-1) + (if seam a i then 0 else unit u)

def panelPoint (a b : Nat) (f : Panel) (u v : Bool) : Point :=
  (if seam a f.x then u else if seam b f.y then v else f.layer,
   frontCoord a f.x u, frontCoord b f.y v)

def place (a b : Nat) (p : Cell) : Point :=
  (back a p.1 ^^ back b p.2, position a p.1, position b p.2)

def corner (a b : Nat) (p : Cell) (u v : Bool) : Cell :=
  (step a p.1 u, step b p.2 v)

def flipAt (a i : Nat) (l : Bool) := if seam a i then l else reverseAt a i

theorem step_position {a t : Nat} (ha : 1<a) (h : t<2*a) (l u : Bool) :
    position a (step a t u) =
      frontCoord a (indexAt a t) (u ^^ flipAt a t l) := by
  simp only [frontCoord,side_eq h]
  simp only [flipAt,position,step,indexAt,unit]
  by_cases z : t=0
  · subst t
    cases u <;> simp [seam,show 1≤a by omega,show 1≠2*a by omega]
  by_cases s : t=a
  · subst t
    cases u <;> simp [seam,show a+1≠2*a by omega,show ¬a+1≤a by omega] <;> omega
  by_cases r : a<t
  · by_cases e : t+1=2*a
    · cases u <;> simp [seam,z,s,reverseAt,r,Nat.not_le.mpr r,e] <;> omega
    · cases u <;> simp [seam,z,s,reverseAt,r,Nat.not_le.mpr r,e,show ¬t+1≤a by omega] <;> omega
  · have le : t+1≤a := by omega
    cases u <;> simp [seam,z,s,reverseAt,r,Nat.le_of_not_gt r,le,show t+1≠2*a by omega] <;> omega

theorem step_back {a t : Nat} (ha : 1<a) (h : t<2*a) (u : Bool) :
    back a (step a t u) = (back a t ^^ (seam a t && u)) := by
  cases u
  · simp [step]
  by_cases z : t=0
  · subst t
    simp [back,seam,step,reverseAt,show 1≠2*a by omega,show ¬a<1 by omega]
  by_cases s : t=a
  · subst t
    simp [back,seam,step,reverseAt,show a+1≠2*a by omega,z]
  by_cases r : a<t
  · by_cases e : t+1=2*a
    · simp [back,seam,step,reverseAt,z,s,r,e]
    · simp [back,seam,step,reverseAt,z,s,r,e,show a<t+1 by omega]
  · simp [back,seam,step,reverseAt,z,s,r,show t+1≠2*a by omega,show ¬a<t+1 by omega]

theorem aligned {a b : Nat} {p : Cell} (ha : 1<a) (hb : 1<b) (h : Legal a b p) :
    ∃ r s : Bool, ∀ u v : Bool, place a b (corner a b p u v) =
      panelPoint a b (face a b p) (u ^^ r) (v ^^ s) := by
  let l := back a p.1 ^^ back b p.2
  refine ⟨flipAt a p.1 l,flipAt b p.2 l,?_⟩
  intro u v
  simp only [place,corner,panelPoint,face,side_eq h.1.1,side_eq h.1.2,
    step_position ha h.1.1 l,step_position hb h.1.2 l,step_back ha h.1.1,step_back hb h.1.2,
    Prod.mk.injEq,and_true]
  unfold flipAt l
  have no := h.2
  revert no
  cases seam a p.1 <;> cases seam b p.2 <;> simp only [Bool.false_eq_true, not_false_eq_true,
    and_false,false_and, and_true,not_true_eq_false,true_implies,false_implies,if_true,if_false] <;>
    cases back a p.1 <;> cases back b p.2 <;> cases u <;> cases v <;> rfl

def reduce (a : Nat) (i : Int) := (i % (2*(a:Int))).toNat

theorem reduce_lt {a : Nat} (ha : 1<a) (i : Int) : reduce a i < 2*a := by
  have r := Int.emod_lt_of_pos i (show 0 < 2*(a:Int) by omega)
  unfold reduce
  omega

theorem step_reduce {a : Nat} (ha : 1<a) (i : Int) (u : Bool) :
    reduce a (i+unit u) = step a (reduce a i) u := by
  cases u
  · simp [unit,step]
  have lo := Int.emod_nonneg i (show 2*(a:Int)≠0 by omega)
  have hi := Int.emod_lt_of_pos i (show 0 < 2*(a:Int) by omega)
  simp only [step,reduce,unit,if_true,Int.natCast_one]
  rw [← Int.emod_add_emod i (2*a) 1]
  split
  · rw [show i%(2*(a:Int))+1=2*a by omega,Int.emod_self]
    rfl
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

def residue (a b : Nat) (x y : Int) : Cell := (reduce a x, reduce b y)
def vertex (a b : Nat) (x y : Int) := place a b (residue a b x y)

/-- For all integer labels, positive or negative, the image of each unit
    square is the affine grid square at its assigned surface address.
    The function on the left depends only on the vertex. -/
theorem four_corners {a b : Nat} (ha : 1<a) (hb : 1<b) (x y : Int)
    (hz : Legal a b (residue a b x y)) :
    ∃ r s : Bool, ∀ u v : Bool, vertex a b (x+unit u) (y+unit v) =
      panelPoint a b (face a b (residue a b x y)) (u ^^ r) (v ^^ s) := by
  obtain ⟨r,s,h⟩ := aligned ha hb hz
  refine ⟨r,s,fun u v => ?_⟩
  simp only [vertex,residue,step_reduce ha,step_reduce hb]
  exact h u v

#print axioms four_corners
end Nets.Thin
