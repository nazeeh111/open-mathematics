import ActiveCore

/-! A disjoint shortcut can include the original endpoint pulses in
the auxiliary problem. -/
namespace Morgan.Bank.Road
open Sweep DiskWords

def sectionAt (r : Road) (i j : Nat) := (r.rest i).front (j-i)

variable {r : Road} {i j m : Nat}

theorem section_lets (r : Road) (i j : Nat) :
    (r.sectionAt i j).word = r.letters i (j-i) := by
  rw [word,sectionAt,front_letters,rest_letters,Nat.add_zero]
  rfl

theorem Good.sectionAt (g : r.Good) (l : i≤r.len) (u : j≤r.len) :
    (r.sectionAt i j).Good :=
  (g.rest l).front (show j-i ≤ r.len-i by omega)

theorem section_size (r : Road) (i j : Nat) : (r.sectionAt i j).len = j-i := rfl

theorem Paper.reduced (v : r.Paper) (k : Nat) (m : k<2)
    (e : flow (r.dir 0) r.word = unit false k) :
    Weave [⟨1,k⟩] (marks (r.base 0) r.word) := by
  obtain ⟨u,f,w⟩ := v
  have a := (mark_track r.marks_word (r.base 0)).energy_eq
  rw [base_pos,e] at a
  exact (f.single (a:=⟨1,k⟩) (w.energy_eq.trans a.symm) (show Ground ⟨1,k⟩ from ⟨rfl,m⟩)).trans w

theorem flat_replace (t : r.level i=1) (d : r.read i j < 2)
    (v : turn (r.letters i (j-i))=0) (e : flow false (r.letters i (j-i))=unit false (r.read i j))
    (a : (r.sectionAt i j).Paper) : r.replaces i j := by
  have b : (r.sectionAt i j).dir 0=false := by
    have h := r.grade_pos i
    rw [t] at h
    exact h.symm
  have c : (r.sectionAt i j).base 0=1 := by rw [base,b];rfl
  have q := a.reduced (r.read i j) d (by rw [b,section_lets,e])
  rw [section_lets,c] at q
  unfold replaces
  rw [mark_zero d,t,marks,if_pos d,marks]
  exact ⟨v,q⟩

theorem Clip.flatten (d : r.Clip i (j+1)) (t : r.level i=1)
    (z : r.read i (j+1)<2) (v : turn (r.letters i (j+1-i))=0)
    (e : flow false (r.letters i (j+1-i))=unit false (r.read i (j+1)))
    (f : (r.sectionAt i (j+1)).Active) (u : j+1-i<r.len)
    (x : r.straight i) (y : r.straight j) (g : r.Good) (a : r.Active)
    (s : ActiveBefore r.len) : r.Paper := by
  have := d.dist
  have := d.last
  exact d.used (flat_replace t z v e (s _ u (g.sectionAt (by omega) d.last) f)) x y g a s

theorem Clip.dual_terminal (d : r.Clip i (j+1)) (x : r.straight i) (y : r.straight j)
    (u : r.level i = r.level j) :
    turn (r.letters i (j+1-i))=0 := by
  have l := d.dist
  have k := d.odd
  have q := height_bridge (show i+1<j by omega) x
  rw [middle_word r (by omega),turn_cons,turn_app,turn_cons,mark_zero ((r.is_pulse i).mpr x),
    mark_zero ((r.is_pulse j).mpr y),show turn []=0 from rfl]
  omega

end Morgan.Bank.Road
