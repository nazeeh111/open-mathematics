import HeightLanguage
import TunnelDiagram

/-! A direct physical test of the minority-edge example on pp. 20–21
of Morgan (2012). The bit order is east, then south, at each cell.
Zero denotes mountain. Ranks increase from bottom to top. -/
namespace ThreeRows.Rectangles.ENWS
open Bounded.Bits

def code : Word := #[true,true,true,false,true,false,true,true,true,true,false,true,false]

def m := sheetAt 2 5 (labels code)

def w (p : Point) : Nat :=
  (#[4,3,5,0,9,1,2,6,7,8] : Array Nat)[p.row*5+p.col]!

-- Read the four physical directions independently of the stack.
-- The tuple order is north, east, south, west.
def vertex (i : Nat) :=
  (code[2*i]!, code[min (2*i+3) 8]!, code[9+i]!, code[2*i+1]!)

theorem minority :
    code[1]! = true ∧
    vertex 0 = (true,false,true,true) ∧
    vertex 1 = (true,false,false,false) ∧
    vertex 2 = (true,true,true,false) ∧
    vertex 3 = (true,true,false,true) := by decide

def pt (i : Fin 2) (j : Fin 5) : Point := ⟨i.val,j.val⟩

def edge (e : Fin 13) : Point × Point × Nat :=
  if e.val < 5 then
    let i := e.val
    let a : Point := ⟨0,i⟩
    let b : Point := ⟨1,i⟩
    (early a b (m.south 0 i), late a b (m.south 0 i),2)
  else
    let r := (e.val-5)/4
    let i := (e.val-5)%4
    let a : Point := ⟨r,i⟩
    let b : Point := ⟨r,i+1⟩
    (early a b (m.east r i),late a b (m.east r i),i%2)

theorem covered {a b p} (h : Edge m a b p) : ∃ e, edge e = (a,b,p) := by
  cases h with
  | @down r i hr hi =>
    change r+1 < 2 at hr
    change i < 5 at hi
    have : r = 0 := by omega
    subst r
    exact ⟨⟨i,by omega⟩,by simp [edge,hi]⟩
  | @across r i hr hi =>
    change r < 2 at hr
    change i+1 < 5 at hi
    refine ⟨⟨5+4*r+i,by omega⟩,?_⟩
    simp only [edge,if_neg (show ¬5+4*r+i < 5 by omega),
      show (5+4*r+i-5)/4 = r by omega,show (5+4*r+i-5)%4 = i by omega]

set_option maxHeartbeats 4000000 in
theorem injective : ∀ r c s d, w (pt r c) = w (pt s d) → r = s ∧ c = d := by decide

set_option maxHeartbeats 4000000 in
theorem upward : ∀ e, w (edge e).1 < w (edge e).2.1 := by decide

set_option maxHeartbeats 9000000 in
theorem clear : ∀ e f, (edge e).2.2 = (edge f).2.2 →
    ¬ (w (edge e).1 < w (edge f).1 ∧ w (edge f).1 < w (edge e).2.1 ∧
      w (edge e).2.1 < w (edge f).2.1) := by decide

theorem stack : Valid m w := by
  constructor
  · rintro ⟨r,c⟩ ⟨s,d⟩ hr hs e
    have a := injective ⟨r,hr.1⟩ ⟨c,hr.2⟩ ⟨s,hs.1⟩ ⟨d,hs.2⟩ e
    exact Point.mk.injEq _ _ _ _ |>.mpr ⟨congrArg Fin.val a.1,congrArg Fin.val a.2⟩
  · intro a b p h
    obtain ⟨k,hk⟩ := covered h
    have u := upward k
    rw [hk] at u
    exact u
  · intro a b c d p h g
    obtain ⟨k,hk⟩ := covered h
    obtain ⟨j,hj⟩ := covered g
    have u := clear k j
    rw [hk,hj] at u
    exact u rfl

theorem folds : atHeight 2 code :=
  (at_two code).mpr ⟨by decide,by decide,w,stack⟩

theorem diagram : ∃ t, Tunnels.Diagram m t :=
  ⟨_,Tunnels.to_diagram rfl stack⟩

#print axioms minority
#print axioms folds
#print axioms diagram
end ThreeRows.Rectangles.ENWS
