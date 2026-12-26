import GateFlow

/-! Removing the two extreme markers preserves all transit totals. It preserves activity if the positive end has no ancestor. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

def central (r : Road) := r.sectionAt 1 (r.len-1)
def Uncovered (r : Road) := ∀ k, k<r.len → r.straight k → ¬r.transit k 0

theorem Gate.central_short (c : r.Gate) : r.central.len<r.len := by
  change r.len-1-1<r.len
  have := c.bound
  omega

theorem Gate.central_good (c : r.Gate) : r.central.Good :=
  c.good.sectionAt c.ends.1 (Nat.sub_le _ _)

theorem Gate.central_base (c : r.Gate) : r.central.base 0=r.base 0 := by
  change r.base 1=r.base 0
  rw [base,base,c.first]

theorem Gate.frame (c : r.Gate) :
    r.word = r.read 0 1 :: (r.central.word ++ [r.read 0 1]) := by
  have u := c.bound
  have h := middle_word r (show 0<r.len-1 by omega)
  rw [← c.pair.same c.good c.active,Nat.sub_add_cancel c.ends.1,Nat.sub_zero] at h
  rw [central,section_lets]
  exact h

theorem Gate.central_turn (c : r.Gate) : turn r.central.word=1 := by
  have a := c.grade_one
  rw [c.frame,turn_cons,turn_app,turn_cons,mark_zero ((is_pulse r 0).mpr c.first),
    show turn []=0 from rfl] at a
  omega

theorem Gate.central_flow (c : r.Gate) : flow (r.central.dir 0) r.central.word=0 := by
  have a := c.flow_zero
  have s : r.central.dir 0 = r.dir 0 := c.first.symm
  have t : DiskWords.run (r.dir 0) r.central.word = false := by
    rw [← s,central,section_lets]
    change DiskWords.run (r.dir 1) _ = _
    rw [letters_run,Nat.add_sub_of_le (show 1≤r.len-1 by have := c.bound;omega)]
    exact c.pair.pair.2.1.2
  have u := (is_pulse r 0).mpr c.first
  rw [c.frame,flow,DiskWords.step,if_pos u,flow_app,t,flow,flow,c.plus,DiskWords.unit,DiskWords.unit,
    if_pos u,if_pos u] at a
  rw [s,c.plus]
  simp only [Bool.false_eq_true,if_false,if_true] at a
  omega

theorem Gate.use_center (c : r.Gate) (h : r.central.Paper) : r.Paper := by
  have w := h.perfect c.central_flow
  rw [c.central_base] at w
  have m := (is_pulse r 0).mpr c.first
  refine ⟨[],fun _ h => by simp at h,?_⟩
  rw [c.frame,marks,if_pos m,marks_app,c.central_turn,marks,if_pos m,marks]
  exact Weave.clasp ⟨m,m,.inl ⟨rfl,rfl⟩⟩ w

theorem Gate.common (c : r.Gate) (l : 0<i) (h : i+1<r.len) (p : r.straight i) :
    r.transit i 0 ↔ r.transit i (r.len-1) := by
  constructor
  · exact fun m => m.trans c.pair.goes
  intro m
  have d := c.pair
  have s := c.good.forest (by omega : i<r.len) d.left d.right p d.pulse m d.goes (by omega)
  exact s.resolve_right (fun w => d.pair.2.1.1.2 i (by omega) w m)

theorem Gate.central_total (c : r.Gate) (l : i<r.central.len) (p : r.central.straight i) :
    total (r.central.signal i) r.central.len =
      (if r.central.dir i then -r.central.weight i else 0) := by
  change i<r.len-1-1 at l
  have b : 1+i<r.len := by omega
  have q : r.straight (1+i) := p
  have z := c.common (by omega : 0<1+i) (by omega) q
  have x : r.signal (1+i) 0 + r.signal (1+i) (r.len-1) = 0 := by
    by_cases m : r.transit (1+i) 0
    · rw [signal_on m,signal_on (z.mp m),(c.pair.direction c.good c.active).2.2];omega
    rw [signal_off m,signal_off (mt z.mpr m),Int.add_zero]
  have t := (c.active (1+i) b q).2
  have f := r.total_rest 1 i (r.len-1-1)
  rw [Nat.add_sub_of_le (show 1≤r.len-1 by omega),total_step,show total (r.signal (1+i)) 0=0 from rfl] at f
  have y := total_step (r.signal (1+i)) (r.len-1)
  rw [Nat.sub_add_cancel c.ends.1] at y
  change total ((r.rest 1).signal i) (r.len-1-1) =
      (if r.dir (1+i) then -r.weight (1+i) else 0)
  omega

theorem Gate.central_active (c : r.Gate) (e : r.Uncovered) : r.central.Active := by
  intro i l p
  refine ⟨?_,c.central_total l p⟩
  change i<r.len-1-1 at l
  have b : 1+i<r.len := by omega
  have q : r.straight (1+i) := p
  have w := (c.active (1+i) b q).1
  have f := r.total_rest 1 i i
  rw [total_step,signal_off (e _ b q),show total (r.signal (1+i)) 0=0 from rfl,Int.zero_add,Int.zero_add] at f
  have z : r.level 1=r.base 0 := by
    rw [level_step,mark_zero ((is_pulse r 0).mpr c.first),level,letters,show turn []=0 from rfl,Int.add_zero,Int.add_zero]
  rw [f,rest_level,z] at w
  rw [level,c.central_base,central,sectionAt,front_letters]
  exact w

theorem Gate.solve (c : r.Gate) (e : r.Uncovered) (s : ActiveBefore r.len) :
    r.Paper := c.use_center (s _ c.central_short c.central_good (c.central_active e))

#print axioms Gate.solve

end Morgan.Bank.Road
