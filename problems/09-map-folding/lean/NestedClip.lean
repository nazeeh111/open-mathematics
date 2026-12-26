import LoopClosure
import NoTransit

/-! A positive nested shortcut on the two complementary sides of a
cut. The original straight marks are equal. Neither visibility nor a
gate condition is needed on the deleted portion. -/
namespace Morgan.Bank.Road
open Sweep DiskWords

structure Nesting (r : Road) (i j : Nat) : Prop where
  clip : r.Clip i (j+1)
  loop : r.Closing i j
  pulse : r.straight i
  equal : r.read i (i+1) = r.read j (j+1)
  outer : r.read i (j+1) = 2
  inner : r.read j (i+1) = 2

variable {r : Road} {i j : Nat}

theorem middle_word (r : Road) (l : i<j) :
    r.letters i (j+1-i) =
    r.read i (i+1) :: (r.letters (i+1) (j-(i+1)) ++ [r.read j (j+1)]) := by
  rw [show j+1-i=(j-(i+1)+1)+1 by omega,letters,letters_split r _ _ 1,
    Nat.add_sub_of_le l,letters,letters]

theorem Clip.grade_delta (e : r.Clip i j) :
    (r.clipped i j).grade + turn (r.letters i (j-i)) =
    r.grade + riseOf (r.read i j) := by
  have x : takeIndex i j (r.clipped i j).len = r.len := by
    have := e.last
    simp only [takeIndex,clipped]
    split <;> omega
  have d := e.dist
  have c : (r.clipped i j).base 0 = r.base 0 := by
    change r.base (takeIndex i j 0) = _
    rw [show takeIndex i j 0=0 from if_pos (Nat.zero_le _)]
  have b : (r.clipped i j).base (r.clipped i j).len = r.base r.len := by
    change r.base (takeIndex i j _) = _
    rw [x]
  simp only [grade,b,c,clip_word,section_word (show i≤j by omega) e.last,
    turn_app,turn_cons,show turn []=0 from rfl,Int.add_zero]
  omega

theorem Nesting.angle (w : r.Nesting i j) (g : r.Good) (v : r.Visible) (h : r.grade=2) :
    turn (r.letters (i+1) (j-(i+1)))=1 ∧ turn (r.arcLoop i j).word=2 := by
  have e := w.clip.grade_delta
  have b := (w.clip.good g).classify (w.clip.visible v) w.clip.smaller.1
  have f := (w.loop.circuit g).four
  have u := (is_pulse r i).mpr w.pulse
  rw [h,middle_word r (Nat.lt_of_succ_lt w.loop.dist),w.outer,turn_cons,turn_app,turn_cons,
    ← w.equal,mark_zero u,show riseOf 2=1 from rfl,show turn []=0 from rfl] at e
  have z : turn (r.arcLoop i j).word = turn (r.letters (i+1) (j-(i+1)))+1 := by
    rw [w.loop.word,turn_app,turn_cons,w.inner]; rfl
  omega

theorem Nesting.contract (w : r.Nesting i j) (g : r.Good)
    (a : turn (r.letters (i+1) (j-(i+1)))=1) (s : Shorter r.len) : r.replaces i (j+1) := by
  have b : turn (r.arcLoop i j).word=2 := by
    rw [w.loop.word,turn_app,turn_cons,a,w.inner]; rfl
  have m := w.loop.last
  have c := (w.loop.circuit g).complete b (show j-i < r.len by omega) s
  have u := (is_pulse r i).mpr w.pulse
  have e : pos ((r.arcLoop i j).base 0) = pos (r.level i) := by
    rw [grade_pos,base_pos]
    change r.dir (midIndex i j 0)=r.dir i
    rw [w.loop.start]; exact w.pulse.symm
  rw [w.loop.word,w.inner,marks_app,show ∀ z, marks z [2]=[] from fun _ => rfl,
    List.append_nil] at c
  have d := reheight e c
  rw [replaces,middle_word r (Nat.lt_of_succ_lt w.loop.dist),w.outer,← w.equal]
  constructor
  · rw [turn_cons,turn_app,turn_cons,a,mark_zero u]; rfl
  rw [show marks (r.level i) [2]=[] from rfl,marks,if_pos u,marks_app,a,marks,if_pos u,marks]
  exact Weave.clasp ⟨u,u,.inl ⟨rfl,rfl⟩⟩ d

theorem Nesting.solve (w : r.Nesting i j) (s : Shorter r.len) : r.Solved :=
  fun g v l h => w.clip.solve (w.contract g (w.angle g v h).1 s) s g v l h

end Morgan.Bank.Road
