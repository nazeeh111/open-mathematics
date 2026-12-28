import MarkList

namespace Morgan.DiskWords

def adjust (d : Int) (p : Pulse) : Pulse := ⟨p.h+d,p.mark⟩

variable {a b : Pulse} {x y : List Pulse} {d : Int}

theorem adjust_same (h : d%2=0) (t : Together a b) :
    Together (adjust d a) (adjust d b) := by
  have p : pos (a.h+d) = pos a.h := by
    unfold pos
    rw [show (a.h+d)%2=a.h%2 by omega]
  obtain ⟨u,w,v⟩ := t
  refine ⟨u,w,?_⟩
  simp only [adjust,p]
  rcases v with ⟨r,f⟩|⟨r,f,g⟩
  · exact .inl ⟨by omega,f⟩
  exact .inr ⟨r,f,by omega⟩

theorem Weave.adjusted (z : d%2=0) (w : Weave x y) :
    Weave (x.map (adjust d)) (y.map (adjust d)) := by
  induction w with
  | nil => exact .nil
  | bare b => exact .bare b
  | app _ _ ih jh => simpa using ih.app jh
  | clasp t _ ih => simpa using Weave.clasp (adjust_same z t) ih

end Morgan.DiskWords

namespace Morgan.Bank.Road
open DiskWords Sweep

theorem marks_add (x : Word) (h d : Int) :
    marks (h+d) x = (marks h x).map (adjust d) := by
  induction x generalizing h with
  | nil => rfl
  | cons a x ih =>
    rw [marks,marks,show h+d+riseOf a=h+riseOf a+d by omega]
    split <;> simp [ih,adjust]

theorem reheight {x : Word} {h k : Int} (p : pos h = pos k) (t : Weave [] (marks h x)) :
    Weave [] (marks k x) := by
  have w : (k-h)%2=0 := by
    unfold pos at p
    simp only [decide_eq_decide] at p
    omega
  have e := t.adjusted w
  rw [← marks_add,show h+(k-h)=k by omega] at e
  exact e

theorem base_pos (r : Road) (i : Nat) : pos (r.base i)=r.dir i := by
  unfold base; cases r.dir i <;> rfl

theorem parity (r : Road) (i j : Nat) :
    pos (r.base i + turn (r.letters i j)) = r.dir (i+j) := by
  have h := (mark_track (marks_first r i j) (r.base i)).run_eq
  rw [base_pos,letters_run] at h
  exact h.symm

theorem grade_pos (r : Road) (i : Nat) : pos (r.level i)=r.dir i := by
  simpa [level] using parity r 0 i

end Morgan.Bank.Road
