import RootedOrder

/-! Compute the marker sequence on one arm directly from its physical order. -/
namespace Morgan.Bank
open Comb Sweep DiskWords

def down (p : Pulse) : Pulse := ⟨p.h-1,p.mark⟩

def echo (s : List Pulse) := s ++ s.reverse.map down

def Board.events (b : Board) (i : Nat) : Nat → List Pulse
  | 0 => []
  | k+1 =>
    let s := b.events (i+1) k
    if b.step i < 2 then ⟨b.ordinate i,b.step i⟩ :: s else s

def schedule (b : Board) := echo (b.events 0 (b.s.n-1))

variable {w : Word} {h : Int} {s : List Pulse} {a : Nat}

theorem forward2 (t : Track (h+1) w (h+1-1) s) :
    Track h (2::(w++[3])) (h-1) s := by
  have g : Bent (h+1-1) [3] (h-1) := by rw [show h+1-1=h by omega]; exact .down .nil
  simpa using t.pad (w:=[2]) (.up .nil) g

theorem forward3 (t : Track (h-1) w (h-1-1) s) :
    Track h (3::(w++[2])) (h-1) s := by
  have g : Bent (h-1-1) [2] (h-1) := .up (by rw [show h-1-1+1=h-1 by omega]; exact .nil)
  simpa using t.pad (w:=[3]) (.down .nil) g

theorem through (t : Track h w (h-1) (echo s)) (m : a < 2) :
    Track h (a::(w++[a])) (h-1) (echo (⟨h,a⟩::s)) := by
  have u : Track (h-1) [a] (h-1) [⟨h-1,a⟩] := .step (u:=[]) .nil m (.turns .nil)
  simpa [echo,down] using Track.step (u:=[]) .nil m (t.app u)

theorem one_step (p q x : Bool) (v : Int)
    (k : v = h + riseOf (glyph true p q x))
    (t : Track v w (v-1) (echo s)) :
    Track h (glyph true p q x::(w++[glyph false p q x])) (h-1)
      (echo (if glyph true p q x < 2 then ⟨h,glyph true p q x⟩::s else s)) := by
  subst v
  cases p <;> cases q <;> cases x <;>
    simp [glyph,riseOf] at t ⊢ <;>
    first | exact through t (by decide) | exact forward2 (by simpa using t) |
      exact forward3 (by simpa using t)

variable {v : Strip} {k i : Nat}

theorem Rooted.record (a : Rooted v) (hi : i+k < v.n) :
    Track (a.board.ordinate i) (journey v i k)
      (a.board.ordinate i-1) (echo (a.board.events i k)) := by
  induction k generalizing i with
  | zero => exact .turns (.down .nil)
  | succ k ih =>
    exact one_step (v.dir i) (v.dir (i+1)) (v.hit i) _
      (a.legal.turn a.outer (i:=i) (by change i+1 < v.n; omega))
      (ih (i:=i+1) (by omega))

theorem Rooted.track (a : Rooted v) :
    Track 1 (segment v) 0 (schedule a.board) := by
  have q := a.record (i:=0) (k:=v.n-1) (by have := a.agree.nonempty; omega)
  have k : a.board.ordinate 0 = 1 := by
    simp [Board.ordinate,Board.terminal,Board.load,total,board,direct,a.neg]
  rw [k] at q
  exact q

theorem Rooted.open_of (a : Rooted v) {u} (h : Weave u (schedule a.board))
    (e : ∀ p ∈ u, High p) : Arm (segment v) :=
  arm_of_weave a.track h e

#print axioms Rooted.track
end Morgan.Bank
