import CircuitSolution

namespace Morgan.Bank.Road
open Comb DiskWords Sweep

variable {r : Road} {i j k : Nat}

theorem is_mark (r : Road) (i j : Nat) : r.read i j < 2 ↔ r.dir i = r.dir j := by
  unfold read glyph
  split
  next h => split <;> simp [h]
  next h => simp [h]; split <;> decide

theorem is_pulse (r : Road) (i : Nat) : r.read i (i+1) < 2 ↔ r.straight i :=
  is_mark r i _

theorem level_step (r : Road) (i : Nat) :
    r.level (i+1) = r.level i + riseOf (r.read i (i+1)) := by
  rw [level,level,letters_split,turn_app,Nat.zero_add,letters,letters,turn_cons,
    show turn []=0 from rfl,Int.add_zero,Int.add_assoc]

theorem mark_zero (e : i < 2) : riseOf i = 0 := by
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl

theorem at_one (f : ∀ i, i < k → r.straight i → r.level i=1) :
    FlatList (marks (r.base 0) (r.letters 0 k)) := by
  induction k with
  | zero => simp [letters,marks,FlatList]
  | succ k ih =>
    have a := ih (fun i l => f i (by omega))
    rw [letters_split,marks_app,Nat.zero_add,letters,letters]
    intro b m
    rcases List.mem_append.mp m with p|p
    · exact a b p
    rw [marks] at p
    split at p
    next h =>
      simp only [marks,List.mem_singleton] at p
      subst b
      exact ⟨f k (by omega) ((is_pulse r k).mp h),h⟩
    simp [marks] at p

theorem ground_paper (f : ∀ i, i < r.len → r.straight i → r.level i=1) :
    r.Paper :=
  ⟨_,at_one f,(at_one f).self⟩

theorem Active.trivial (v : r.Active)
    (empty : ∀ i, i < r.len → r.straight i → ∀ k, k < r.len → ¬r.transit i k) :
    r.Paper :=
  ground_paper (fun i l p => (v.no_descendants l p (empty i l p)).2)

theorem Paper.join {a b : Road} (x : a.Paper) (y : b.Paper) (e : r.word = a.word ++ b.word)
    (f : r.base 0 = a.base 0) (h : a.base 0 + turn a.word = b.base 0) : r.Paper := by
  obtain ⟨u,t,w⟩ := x
  obtain ⟨v,d,m⟩ := y
  refine ⟨u++v,?_,?_⟩
  · intro b s; exact (List.mem_append.mp s).elim (t _) (d _)
  rw [e,f,marks_app,h]
  exact w.app m

theorem divide (g : r.Good) (v : r.Visible) (h : r.grade=2) (s : Shorter r.len)
    (l : 0 < i) (u : i < r.len) (a : r.maximal i) (t : r.dir i=false) : r.Paper := by
  have z := Nat.le_of_lt u
  have w := (g.front z)
  have b := (g.rest z)
  have m := (g.fork v l u a (by simp [h,base,t])).1.trans h
  have j := grades z
  have k : (r.rest i).grade=2 := by rw [h,m,base,t] at j; simp at j; omega
  have x := s _ u w (v.both l u a).1 l m
  have y := s _ (show r.len-i < r.len by omega) b (v.rightPart l u a)
    (show 0 < r.len-i by omega) k
  refine Paper.join x y (splice z) rfl ?_
  · change (r.front i).base 0 + turn (r.front i).word = r.base i
    have e : (r.front i).base (r.front i).len=1 := show r.base i=1 by simp [base,t]
    rw [grade,e] at m
    rw [show r.base i=1 by simp [base,t]]; omega


end Morgan.Bank.Road
