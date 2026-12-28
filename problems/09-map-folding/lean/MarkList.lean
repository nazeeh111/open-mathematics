import WeaveRotate

namespace Morgan.Bank.Road
open DiskWords Sweep Comb

def marks (h : Int) : Word → List Pulse
  | [] => []
  | a::x =>
    if a < 2 then ⟨h,a⟩ :: marks h x else marks (h + riseOf a) x

def SmallMarks (x : Word) := ∀ b ∈ x, b < 4

variable {h k : Int} {x y : Word} {u : List Pulse} {r : Road}

theorem mark_track (t : SmallMarks x) (h : Int) :
    Track h x (h + turn x) (marks h x) := by
  induction x generalizing h with
  | nil => rw [show turn []=0 from rfl,Int.add_zero]; exact .turns .nil
  | cons a x ih =>
    have v : SmallMarks x := fun b f => t b (by simp [f])
    have d := t a (by simp)
    rw [marks,turn_cons,← Int.add_assoc]
    by_cases e : a<2
    · have q : riseOf a=0 := by unfold riseOf; (repeat' split) <;> omega
      rw [if_pos e,q,Int.add_zero]
      exact .step (u:=[]) .nil e (ih v h)
    rw [if_neg e]
    rcases (show a=2 ∨ a=3 by omega) with rfl|rfl
    · exact Track.pre (x:=[2]) (.up .nil) (ih v _)
    exact Track.pre (x:=[3]) (.down .nil) (ih v _)

theorem marks_app (h : Int) (x y : Word) :
    marks h (x++y) = marks h x ++ marks (h+turn x) y := by
  induction x generalizing h with
  | nil => simp [marks,turn]
  | cons a x ih =>
    rw [List.cons_append,marks,marks,turn_cons]
    by_cases e : a<2
    · have q : riseOf a=0 := by unfold riseOf; (repeat' split) <;> omega
      simp [e,q,ih]
    simp [e,ih,Int.add_assoc]

theorem marks_up (h : Int) (x : Word) :
    marks (h+2) x = (marks h x).map upTwo := by
  induction x generalizing h with
  | nil => rfl
  | cons a x ih =>
    rw [marks,marks,show h+2+riseOf a=h+riseOf a+2 by omega]
    split <;> simp [ih,upTwo]

theorem marks_move (h : Int) (x y : Word) (d : turn (x++y) = 2)
    (w : Weave [] (marks h (x++y))) : Weave [] (marks (h+turn x) (y++x)) := by
  rw [turn_app] at d
  rw [marks_app] at w
  rw [marks_app,show h+turn x+turn y = h+2 by omega,marks_up]
  exact w.shiftBlock

theorem marks_first (r : Road) (i k : Nat) : SmallMarks (r.letters i k) := by
  induction k generalizing i with
  | zero => intro _ h; contradiction
  | succ k ih =>
    intro b h
    rw [letters] at h
    rcases List.mem_cons.mp h with rfl|m
    · unfold read glyph
      split <;> split <;> decide
    exact ih _ _ m

theorem marks_word (r : Road) : SmallMarks r.word := marks_first _ _ _

def Paper (r : Road) :=
  ∃ u, FlatList u ∧ Weave u (marks (r.base 0) r.word)

theorem Paper.perfect (v : r.Paper) (m : flow (r.dir 0) r.word=0) :
    Weave [] (marks (r.base 0) r.word) := by
  obtain ⟨u,f,w⟩ := v
  have p : DiskWords.pos (r.base 0)=r.dir 0 := by unfold base; cases r.dir 0 <;> rfl
  have q := (mark_track r.marks_word (r.base 0)).energy_eq
  rw [p,m] at q
  exact (f.zero (w.energy_eq.trans q.symm)).trans w

theorem Paper.endOk (v : r.Paper) (h : r.Reaches) (t : r.dir r.len=false) :
    Upper r.capEnd := by
  obtain ⟨u,f,w⟩ := v
  have b := mark_track r.marks_word (r.base 0)
  unfold Reaches at h
  rw [h,show r.base r.len=1 by simp [base,t]] at b
  have a : Bent 0 (r.pad 0) (r.base 0) := by
    cases e : r.dir 0
    · simp only [pad,base,e,Bool.false_eq_true,if_false]; exact .up .nil
    simp only [pad,base,e,if_true]; exact .nil
  exact w.upper (by
    intro p e
    obtain ⟨z,j⟩ := f p e
    exact ⟨by omega,by omega,j⟩) (b.pad a (y:=[3]) (.down .nil))

end Morgan.Bank.Road
