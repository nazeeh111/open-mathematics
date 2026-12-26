import PulseWork

/-! There are only four possible pairs of signed totals on a
circuit. In particular a circuit with excess two has zero pulse
weight. -/
namespace Morgan.Bank.Road
open Arches Sweep DiskWords

variable {r : Road} {i : Nat}

theorem Circuit.increments (c : r.Circuit) (l : i ≤ r.len) :
    total (r.spin false) i = flow (r.dir 0) (r.letters 0 i) - turn (r.letters 0 i) ∧
    total (r.spin true) i = flow (r.dir 0) (r.letters 0 i) + turn (r.letters 0 i) := by
  induction i with
  | zero => constructor <;> rfl
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨x,y⟩ := c.turn_pair (i:=i) l
    rw [total_step,total_step,a,b,letters_split r 0 i 1,flow_app,letters_run,turn_app,
      Nat.zero_add,letters,letters,turn_cons,flow,flow,show turn []=0 from rfl,x,y]
    constructor <;> omega

theorem Circuit.four (c : r.Circuit) :
    (turn r.word=2 ∧ flow (r.dir 0) r.word=0) ∨
    (turn r.word= -2 ∧ flow (r.dir 0) r.word=0) ∨
    (turn r.word=0 ∧ flow (r.dir 0) r.word=2) ∨
    (turn r.word=0 ∧ flow (r.dir 0) r.word= -2) := by
  obtain ⟨x,y⟩ := c.increments (Nat.le_refl _)
  have a := c.spin_bound false
  have b := c.spin_bound true
  unfold word
  omega

theorem Circuit.balanced (c : r.Circuit) (h : turn r.word=2) :
    flow (r.dir 0) r.word=0 := by have := c.four; omega

theorem Circuit.rolled (c : r.Circuit) (l : i < r.len) :
    turn (r.roll i).word = turn r.word := by
  rw [c.roll_word l,turn_app]
  have e : r.word = r.letters 0 i ++ r.letters i (r.len-i) := by
    simpa [word,Nat.add_sub_of_le (Nat.le_of_lt l)] using r.letters_split 0 i (r.len-i)
  rw [e,turn_app,Int.add_comm]

#print axioms Circuit.four
end Morgan.Bank.Road
