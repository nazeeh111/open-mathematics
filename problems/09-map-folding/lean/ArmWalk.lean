import StripBoundary
import OpenArms

/-! Read the out-and-back walk on one side of an arbitrary column. -/
namespace Morgan.Bank
open Comb Sweep DiskWords

def journey (v : Strip) (i : Nat) : Nat → Word
  | 0 => [3]
  | k+1 => glyph true (v.dir i) (v.dir (i+1)) (v.hit i) ::
      (journey v (i+1) k ++ [glyph false (v.dir i) (v.dir (i+1)) (v.hit i)])

def segment (v : Strip) := journey v 0 (v.n-1)
def flipIf (p x : Bool) := if p then !x else x
def opposite (p q h : Bool) := if p = q then h else !h

def right (v : Strip) (k : Nat) : Strip where
  n := v.n-k
  dir i := flipIf (v.dir k) (v.dir (k+i))
  hit i := v.hit (k+i)

def left (v : Strip) (k : Nat) : Strip where
  n := k+1
  dir i := flipIf (v.dir k) (v.dir (k-i))
  hit i := opposite (v.dir (k-i-1)) (v.dir (k-i)) (v.hit (k-i-1))

variable {v : Strip} {k i j : Nat}

theorem journey_len (v : Strip) (i j : Nat) : (journey v i j).length = 2*j+1 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [journey,List.length_cons,List.length_append,ih]
    simp; omega

theorem right_neg (v : Strip) (k : Nat) : (right v k).dir 0 = false := by
  simp only [right,flipIf,Nat.add_zero]
  cases v.dir k <;> rfl

theorem left_neg (v : Strip) (k : Nat) : (left v k).dir 0 = false := by
  simp only [left,flipIf,Nat.sub_zero]
  cases v.dir k <;> rfl

theorem flipped (r p q h : Bool) : glyph r (!p) (!q) h = glyph (!r) p q h := by
  cases r <;> cases p <;> cases q <;> cases h <;> rfl

theorem inverted (r p q h : Bool) :
    glyph r q p (opposite p q h) = glyph r p q h := by
  cases r <;> cases p <;> cases q <;> cases h <;> rfl

theorem reversed (r p q h : Bool) :
    glyph r (!q) (!p) (opposite p q h) = glyph (!r) p q h := by
  rw [flipped,inverted]

theorem trip_sign (v : Strip) (i j : Nat) :
    run (v.dir i) (journey v i j) = !v.dir i := by
  induction j generalizing i with
  | zero => simp [journey,DiskWords.step]
  | succ j ih =>
    rw [journey,run_cons,run_cat]
    have e : DiskWords.step (v.dir i) (glyph true (v.dir i) (v.dir (i+1)) (v.hit i)) =
        v.dir (i+1) := by cases v.dir i <;> cases v.dir (i+1) <;> cases v.hit i <;> rfl
    rw [e,ih,run_cons,run_nil]
    cases v.dir i <;> cases v.dir (i+1) <;> cases v.hit i <;> rfl

end Morgan.Bank
