import FacingClose

/-! A local test for when the height between successive steps drops. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


/-- No pulse contributes charge on the open segment. -/
theorem successive.zero_flow (s : r.successive i j)
    (b : Bool) (l : i<k) (u : k+n≤j) :
    flow b (r.letters k n)=0 := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih =>
    have t : ¬r.read k (k+1)<2 :=
      fun e => s.no_internal l (by omega) ((is_pulse _ _).mp e)
    rw [letters,flow,DiskWords.unit,if_neg t,ih _ (by omega) (by omega),Int.zero_add]

theorem successive.turn_rise (s : r.successive i j) :
    r.level j = r.level i + turn (r.letters (i+1) (j-(i+1))) := by
  have h : r.level (i+1)=r.level i := by
    rw [level_step,mark_zero ((is_pulse _ _).mpr s.2.2.1),Int.add_zero]
  rw [← h]
  have z := s.1
  have e := letters_split r 0 (i+1) (j-(i+1))
  rw [Nat.add_sub_of_le z,Nat.zero_add] at e
  rw [level,level,e,turn_app,Int.add_assoc]

/-- Closing a run of turns with a down-turn forces change -1.
The other possible circuit total would require change +3,
which violates the one-step bound for consecutive pulses. -/
theorem FacingDown.drop (f : r.FacingDown i j) (c : r.Core) (s : r.successive i j) :
    r.level j = r.level i - 1 := by
  obtain ⟨w,t⟩ := f.close c.good s
  have h := (w.circuit c.good).four
  have l := s.1
  have e : (r.arcLoop i j).dir 0 = r.dir (i+1) :=
    congrArg r.dir w.start
  rw [w.word,t,e,turn_app,flow_app,s.zero_flow _ (by omega) (by omega),flow,
    flow,show turn [3] = -1 by rfl,show ∀ b, DiskWords.unit b 3=0 from fun _ => rfl] at h
  have a := c.stairs s
  rw [peg_before,peg_after] at a
  have v : r.lid i+r.lid j=1 := by
    rcases f with ⟨_,p,q,_⟩|⟨_,p,q,_⟩ <;> simp [lid,p,q]
  have := s.turn_rise
  omega

theorem FacingDown.flat (f : r.FacingDown i j) (c : r.Core) (s : r.successive i j) :
    r.wind (i+1) i = r.wind j j := by
  have h := f.drop c s
  have m : r.base i+r.base j=1 := by
    rcases f with ⟨_,p,q,_⟩|⟨_,p,q,_⟩ <;> simp [base,p,q]
  rw [c.active.enter s.2.1 s.2.2.2.1,c.active.leave (Nat.lt_trans s.1 s.2.1) s.2.2.1] at h
  omega

#print axioms FacingDown.flat

end Morgan.Bank.Road
