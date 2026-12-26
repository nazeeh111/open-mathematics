import UpperTrim
import EditCap

/-! Local changes lift through arbitrary contexts. -/
namespace Morgan.DiskWords
open Sweep

inductive Change (p : Bool) : Word → Word → Prop where
  | same {x} : Change p x x
  | cut {x y} : Erase x y → Change p x y
  | grow {x y} : Edit p x y → Change p x y
  | trans {x y z} : Change p x y → Change p y z → Change p x z

variable {x y z u v : Word} {p q : Bool} {s : Int}

theorem Change.left (w : Word) (h : Change (run p w) x y) :
    Change p (w++x) (w++y) := by
  induction h with
  | same => exact .same
  | cut h => exact .cut (by simpa using h.pad w [])
  | grow h => exact .grow (.left w h)
  | trans _ _ i j => exact .trans i j

theorem Change.right (h : Change p x y) (w : Word) :
    Change p (x++w) (y++w) := by
  induction h with
  | same => exact .same
  | cut h => exact .cut (by simpa using h.pad [] w)
  | grow h => exact .grow (h.right _)
  | trans _ _ i j => exact .trans i j

theorem Change.both (a : Change p x y) (b : Change (run p y) u v) :
    Change p (x++u) (y++v) := (a.right _).trans (.left _ b)

theorem Change.cap (e : Change true x y) (h : Cap x s) : Cap y s := by
  induction e with
  | same => exact h
  | cut e => exact h.peel e
  | grow e => exact h.edit e
  | trans _ _ a b => exact b (a h)

theorem Change.upper (e : Change true x y) (h : Upper x) : Upper y := by
  induction e with
  | same => exact h
  | cut e => exact h.peel e
  | grow e => exact h.edit e
  | trans _ _ a b => exact b (a h)

theorem Change.floor (e : Change false x y) (h : Loose x s) : Loose y s := by
  induction e with
  | same => exact h
  | cut e => exact h.peel e
  | grow e => exact h.edit e
  | trans _ _ a b => exact b (a h)

theorem Change.plus (t : Cap x 0) : Change true [2] x := by
  apply Change.grow
  simpa using Edit.bud (p:=true) (z:=x) (w:=[]) (by exact t)

theorem Change.minus (t : Cap x 0) : Change false [2] x.reverse := by
  apply Change.grow
  simpa using Edit.bud (p:=false) (z:=x.reverse) (w:=[]) (by simpa [Decor] using t)

theorem Change.matchOne (p : Bool) (m : a < 2) : Change p [2] [a,2,a] := by
  have t : Cap [a,2,a] 0 := .pass .leaf m
  cases p
  · exact .minus t
  exact .plus t

theorem opposite {a b : Nat} (m : a < 2) (n : b < 2) (d : a ≠ b) :
    sign b = -sign a := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> first | rfl | contradiction

theorem Change.matchZero (m : a < 2) (n : b < 2) (d : a ≠ b) :
    Change false [] [a,b] := by
  have t : Loose [a,b] 0 := by
    simpa [opposite m n d,show sign a + -sign a = 0 by omega] using (Loose.mark (.mark .nil m) n)
  exact .grow (by simpa using Edit.insert (w:=[]) (.lower t))

theorem Change.matchTwo (m : a < 2) (n : b < 2) (d : a ≠ b) :
    Change false [2,2] [a,2,2,b] := by
  have x : Cap [2,a] (sign a) := by simpa using (Cap.skip .leaf m)
  have y : Cap [2,b] (-(sign a)) := by simpa [opposite m n d] using (Cap.skip .leaf n)
  have t : Cap [3,a,2,2,b] 0 := .raise x y
  exact (show Change false [2,2] [2,3,a,2,2,b] from Change.left [2] (.plus t)).trans (.cut .cr)

def SamePath (p : Bool) (x y : Word) := Change p x y ∧ Change p y x

theorem SamePath.rfl (p : Bool) (x : Word) : SamePath p x x := ⟨.same,.same⟩
theorem SamePath.symm (a : SamePath p x y) : SamePath p y x := And.symm a
theorem SamePath.trans (a : SamePath p x y) (b : SamePath p y z) : SamePath p x z :=
  ⟨a.1.trans b.1,b.2.trans a.2⟩
theorem SamePath.cr (p : Bool) (x : Word) : SamePath p (2::3::x) x :=
  ⟨.cut .cr,.grow (.insert .cr)⟩
theorem SamePath.rc (p : Bool) (x : Word) : SamePath p (3::2::x) x :=
  ⟨.cut .rc,.grow (.insert .rc)⟩
theorem SamePath.pre (w : Word) (a : SamePath (run p w) x y) : SamePath p (w++x) (w++y) :=
  ⟨.left w a.1,.left w a.2⟩
theorem SamePath.post (a : SamePath p x y) (w : Word) : SamePath p (x++w) (y++w) :=
  ⟨a.1.right w,a.2.right w⟩
theorem SamePath.cons (a : Nat) (h : SamePath (step p a) x y) : SamePath p (a::x) (a::y) :=
  .pre [a] h

end Morgan.DiskWords
