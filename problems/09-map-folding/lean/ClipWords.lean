import ClipRoad

namespace Morgan.Bank.Road
open Sweep DiskWords

variable {r : Road} {i j k m : Nat}

theorem left_word (u : k+m ≤ i) :
    (r.clipped i j).letters k m = r.letters k m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [letters,letters,ih (by omega)]
    have e : takeIndex i j k=k := if_pos (by omega)
    have d : takeIndex i j (k+1)=k+1 := if_pos (by omega)
    simp only [read,face,clipped,e,d]

theorem right_word (l : i<k) :
    (r.clipped i j).letters k m = r.letters (takeIndex i j k) m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    have u : takeIndex i j (k+1) = takeIndex i j k+1 := by
      unfold takeIndex; split <;> split <;> omega
    rw [letters,letters,ih (by omega),u]
    simp only [read,face,clipped,u]

theorem clip_word (r : Road) (i j : Nat) :
    (r.clipped i j).word =
      r.letters 0 i ++ ([r.read i j] ++ r.letters j (r.len-j)) := by
  change (r.clipped i j).letters 0 (i+1+(r.len-j)) = _
  rw [Nat.add_assoc,letters_split,Nat.zero_add,left_word (by omega),Nat.one_add,
    letters,right_word (by omega),end_cut]
  simp only [read,face,clipped,start_cut,end_cut,List.cons_append,List.nil_append]

theorem section_word (l : i≤j) (u : j≤r.len) :
    r.word = r.letters 0 i ++ (r.letters i (j-i) ++ r.letters j (r.len-j)) := by
  rw [← show r.letters i (j-i+(r.len-j)) =
             r.letters i (j-i) ++ r.letters j (r.len-j) by
       rw [letters_split,Nat.add_sub_of_le l],
      show j-i+(r.len-j)=r.len-i by omega]
  simpa [word,Nat.add_sub_of_le (Nat.le_trans l u)] using letters_split r 0 i (r.len-i)

def replaces (r : Road) (i j : Nat) :=
  turn (r.letters i (j-i)) = riseOf (r.read i j) ∧
  Weave (marks (r.level i) [r.read i j]) (marks (r.level i) (r.letters i (j-i)))

theorem Clip.grade_eq (e : r.Clip i j) (a : r.replaces i j) :
    (r.clipped i j).grade = r.grade := by
  have x : takeIndex i j (r.clipped i j).len = r.len := by
    have := e.last
    simp only [takeIndex,clipped]
    split <;> omega
  have d := e.dist
  have h := a.1
  have c : (r.clipped i j).base 0 = r.base 0 := by
    change r.base (takeIndex i j 0) = _
    rw [show takeIndex i j 0=0 from if_pos (Nat.zero_le _)]
  have b : (r.clipped i j).base (r.clipped i j).len = r.base r.len := by
    change r.base (takeIndex i j _) = _
    rw [x]
  simp only [grade,b,c,clip_word,section_word (show i≤j by omega) e.last,
    turn_app,h,turn_cons,show turn []=0 from rfl,Int.add_zero]

theorem marks_self (x : Word) (h : Int) : Weave (marks h x) (marks h x) := by
  induction x generalizing h with
  | nil => exact .nil
  | cons a x ih =>
    rw [marks]
    split
    next m => exact Weave.app (.bare m) (ih _)
    exact ih _

theorem Clip.matches (e : r.Clip i j) (a : r.replaces i j) :
    Weave (marks ((r.clipped i j).base 0) (r.clipped i j).word)
      (marks (r.base 0) r.word) := by
  have c : (r.clipped i j).base 0 = r.base 0 := by
    change r.base (takeIndex i j 0)=_
    rw [show takeIndex i j 0=0 from if_pos (Nat.zero_le _)]
  have d := e.dist
  rw [c,clip_word,section_word (show i≤j by omega) e.last]
  simp only [marks_app,turn_cons,show turn []=0 from rfl,Int.add_zero,a.1]
  exact Weave.app (marks_self ..) (Weave.app a.2 (marks_self ..))

theorem Clip.solve (e : r.Clip i j) (a : r.replaces i j) (s : Shorter r.len) :
    r.Solved := by
  intro g v _ h
  obtain ⟨x,l,w⟩ := s _ e.smaller.2 (e.good g) (e.visible v) e.smaller.1
    ((e.grade_eq a).trans h)
  exact ⟨x,l,w.trans (e.matches a)⟩

end Morgan.Bank.Road
