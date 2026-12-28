import OpenCircuit
import MarkShift

/-! A positive circuit is a smaller visible problem after cutting
at the least rank. A rotation does not change the availability of
a complete matching. -/
namespace Morgan.Bank.Road
open DiskWords

def Solved (r : Road) := r.Good → r.Visible → 0 < r.len → r.grade=2 → r.Paper
def Shorter (n : Nat) := ∀ s : Road, s.len < n → s.Solved

variable {r : Road} {i j n : Nat}

theorem Circuit.before (c : r.Circuit) (l : i < r.len) (p : r.lo 0 ≤ r.lo i) (h : 0<i) :
    r.lo 0 < r.lo i := by
  have f (a b : Bool) : r.wall 0 a ≠ r.wall i b :=
    fun e => (Nat.ne_of_gt h) (c.unique c.pos l e).1.symm
  have := f false false
  have := f false true
  have := f true false
  have := f true true
  unfold lo at p ⊢
  omega

theorem Circuit.envelope (c : r.Circuit) (p : ∀ i, i<r.len → r.lo 0 ≤ r.lo i) :
    r.separate.Visible := by
  have strict (i : Nat) (l : 0 < i) (u : i<r.len) :
      r.separate.lo 0 < r.separate.lo i ∧ r.separate.lo r.len < r.separate.lo i := by
    have y := c.before u (p i u) l
    have b (k : Nat) :
        2*r.lo k ≤ r.separate.lo k ∧ r.separate.lo k ≤ 2*r.lo k+1 :=
      ⟨(side_twin _ _ _).1,(side_twin _ _ _).2.1⟩
    have e : r.lo r.len = r.lo 0 := by unfold lo; rw [c.lastWall]
    have := b 0
    have := b r.len
    have := b i
    omega
  exact ⟨fun i l u h => Nat.lt_asymm (strict i l u).1 h.1,
    fun i l u h => Nat.lt_asymm (strict i l u).2 h.1⟩

theorem Circuit.close_low (c : r.Circuit) (p : ∀ i, i<r.len → r.lo 0 ≤ r.lo i)
    (h : turn r.word=2) (s : r.separate.Solved) :
    Weave [] (marks (r.base 0) r.word) := by
  have v := c.envelope p
  have t := c.opened.classify v c.pos
  have m : r.separate.grade=2 := by
    refine t.resolve_left ?_
    unfold grade
    rw [c.same_word,h]
    unfold base
    (repeat' split) <;> omega
  have w := s c.opened v c.pos m
  have b : flow (r.separate.dir 0) r.separate.word = 0 := by
    rw [c.same_word]; exact c.balanced h
  have q := w.perfect b
  rw [c.same_word] at q
  exact q

theorem Circuit.complete (c : r.Circuit) (h : turn r.word=2)
    (u : r.len < n) (s : Shorter n) : Weave [] (marks (r.base 0) r.word) := by
  obtain ⟨k,l,p⟩ := minimum r.lo c.pos
  have a : ∀ i, i<(r.roll k).len → (r.roll k).lo 0 ≤ (r.roll k).lo i := by
    intro i b
    change r.lo (r.shift k 0) ≤ r.lo (r.shift k i)
    rw [show r.shift k 0=k from if_pos l]
    exact p _ (shift_bound l (Nat.le_of_lt b))
  have v := (c.rotate l).close_low a ((c.rolled l).trans h) (s _ u)
  have w := (c.rolled l).trans h
  have f : (r.roll k).base 0 = r.base k := by
    change r.base (r.shift k 0) = _
    rw [show r.shift k 0=k from if_pos l]
  rw [c.roll_word l] at v w
  rw [f] at v
  have b := marks_move _ _ _ w v
  have e : r.letters 0 k ++ r.letters k (r.len-k) = r.word := by
    simpa [word,Nat.add_sub_of_le (Nat.le_of_lt l)] using (r.letters_split 0 k (r.len-k)).symm
  rw [e] at b
  refine reheight ?_ b
  rw [parity,Nat.add_sub_of_le (Nat.le_of_lt l),base_pos,c.lastDir]

end Morgan.Bank.Road
