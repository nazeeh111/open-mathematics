import ArmWalk

namespace Morgan.Bank
open Comb DiskWords

def orient (p : Bool) (x : Word) := if p then x.reverse else x

theorem wrap (p i j h : Bool) (u : Word) :
    orient p (glyph true (flipIf p i) (flipIf p j) h ::
      (u++[glyph false (flipIf p i) (flipIf p j) h])) =
    glyph true i j h::(orient p u++[glyph false i j h]) := by
  cases p <;> simp [orient,flipIf,flipped]

theorem wrap_left (p i j h : Bool) (u : Word) :
    orient (!p) (glyph true (flipIf p j) (flipIf p i) (opposite i j h) ::
      (u++[glyph false (flipIf p j) (flipIf p i) (opposite i j h)])) =
    glyph false i j h::(orient (!p) u++[glyph true i j h]) := by
  cases p <;> simp [orient,flipIf,inverted,reversed]

variable {v : Strip} {i j k t : Nat}

def toRight (v : Strip) (k i j : Nat) :=
  orient (v.dir k) (journey (right v k) i j)
def toLeft (v : Strip) (k i j : Nat) :=
  orient (!v.dir k) (journey (left v k) i j)

theorem toRight_step (hi : k+i+1 < v.n) :
    toRight v k i (j+1) =
      token v (k+i+1)::(toRight v k (i+1) j++[token v (v.period-(k+i+1))]) := by
  obtain ⟨a,b⟩ := half_token (by omega) hi
  rw [a,b,Nat.add_sub_cancel]
  unfold toRight
  rw [journey]
  simp only [right,Nat.add_assoc]
  exact wrap ..

theorem toLeft_step (hi : k < v.n) (h : i < k) :
    toLeft v k i (j+1) =
      token v (v.period-(k-i))::(toLeft v k (i+1) j++[token v (k-i)]) := by
  obtain ⟨a,b⟩ := half_token (v:=v) (i:=k-i) (by omega) (by omega)
  rw [a,b]
  unfold toLeft
  rw [journey]
  simp only [left,← Nat.sub_sub]
  exact wrap_left ..

theorem toRight_zero (v : Strip) (k i : Nat) : toRight v k i 0 = [3] := by
  unfold toRight orient; split <;> rfl
theorem toLeft_zero (v : Strip) (k i : Nat) : toLeft v k i 0 = [3] := by
  unfold toLeft orient; split <;> rfl

end Morgan.Bank
