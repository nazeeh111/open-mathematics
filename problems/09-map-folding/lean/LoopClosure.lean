import ClipWords

/-! Remove the two end markers of a prospective clasp and close
the intervening path on their common page. -/
namespace Morgan.Bank.Road
open Arches Sweep DiskWords

def midIndex (i j k : Nat) := if k=j-i then i+1 else i+1+k
def arcLoop (r : Road) (i j : Nat) : Road :=
  ⟨j-i,fun k => r.wall (midIndex i j k),fun k => r.dir (midIndex i j k)⟩

structure Closing (r : Road) (i j : Nat) : Prop where
  dist : i+1 < j
  last : j < r.len
  page : i%2=j%2
  switch : r.side (i+1) = !r.side j
  self : r.bridge j (i+1)
  inside : ∀ k, i < k → k < j → k%2=i%2 → r.clears j (i+1) k

variable {r : Road} {i j k l : Nat} {a b : Bool}

theorem Closing.start (w : r.Closing i j) : midIndex i j 0 = i+1 := by
  have := w.dist
  unfold midIndex
  split <;> omega

theorem Closing.prev (w : r.Closing i j) : midIndex i j (j-i-1)=j := by
  have := w.dist
  unfold midIndex
  split <;> omega

theorem finish_mid (i j : Nat) : midIndex i j (j-i)=i+1 := if_pos rfl

theorem Closing.inner (w : r.Closing i j) (l : k<j-i) : midIndex i j k ≤ r.len := by
  have := w.last
  unfold midIndex
  split <;> omega

theorem Closing.step (w : r.Closing i j) (l : k<j-i) (e : k+1 ≠ j-i) :
    midIndex i j (k+1) = midIndex i j k+1 ∧ midIndex i j k < r.len ∧
    i < midIndex i j k ∧ midIndex i j k < j ∧ midIndex i j k = i+1+k := by
  have := w.last
  unfold midIndex
  split <;> split <;> omega

theorem Closing.edge (w : r.Closing i j) (l : k<j-i) (t : k%2=(j-i-1)%2) (z : k+1≠j-i) :
    Apart (r.wall j a) (r.wall (i+1) a) (r.wall (midIndex i j k) b)
      (r.wall (midIndex i j (k+1)) b) := by
  have := w.page
  obtain ⟨f,_,u,h,d⟩ := w.step l z
  rw [f]
  exact w.inside _ u h (by omega) _ _

theorem Closing.along (w : r.Closing i j) (g : r.Good)
    (u : k < j-i) (v : l < j-i) (p : k%2=l%2) (d : k ≠ l ∨ a ≠ b) :
    Apart (r.wall (midIndex i j k) a) (r.wall (midIndex i j (k+1)) a)
      (r.wall (midIndex i j l) b) (r.wall (midIndex i j (l+1)) b) := by
  have := w.dist
  have := w.last
  have := w.page
  by_cases t : k+1=j-i
  · rw [t,finish_mid,show k=j-i-1 by omega,w.prev]
    by_cases m : l+1=j-i
    · rw [m,finish_mid,show l=j-i-1 by omega,w.prev]
      have n := d.resolve_left (by omega)
      cases a <;> cases b
      · contradiction
      · exact w.self
      · apply swap w.self <;> apply g.ne <;> first | omega | exact .inr (by decide)
      contradiction
    exact w.edge v (by omega) m
  obtain ⟨e,f,h,q,rk⟩ := w.step u t
  by_cases m : l+1=j-i
  · rw [m,finish_mid,show l=j-i-1 by omega,w.prev]
    have y := w.edge (a:=b) (b:=a) u (by omega) t
    rw [e] at y ⊢
    apply swap y <;> apply g.ne <;> first | omega | exact .inl (by omega)
  obtain ⟨x,y,_,_,rl⟩ := w.step v m
  rw [x,e]
  exact g.along f y (by omega) (d.imp_left (by omega))

theorem Closing.circuit (w : r.Closing i j) (g : r.Good) :
    (r.arcLoop i j).Circuit := by
  have := w.dist
  have := w.page
  have x : midIndex i j (j-i) = midIndex i j 0 := (finish_mid i j).trans w.start.symm
  refine ⟨show 0 < j-i by omega,show (j-i)%2=0 by omega,
    congrArg r.wall x,congrArg r.dir x,?_,?_,fun l u p d => w.along g l u p d,?_⟩
  · intro k l a b u v e
    obtain ⟨f,y⟩ := g.unique (i:=midIndex i j k) (j:=midIndex i j l)
      (a:=a) (b:=b) (w.inner u) (w.inner v) e
    change k < j-i at u
    change l < j-i at v
    rw [midIndex,midIndex,if_neg (by omega),if_neg (by omega)] at f
    exact ⟨by omega,y⟩
  · intro k l u v t
    apply g.seam (w.inner (k:=k) u) (w.inner (k:=l) v)
    change k < j-i at u
    change l < j-i at v
    rw [midIndex,midIndex,if_neg (by omega),if_neg (by omega)]
    omega
  intro k l
  change k < j-i at l
  change r.side (midIndex i j (k+1)) = !r.side (midIndex i j k)
  by_cases e : k+1=j-i
  · rw [e,finish_mid,show k=j-i-1 by omega,w.prev]
    exact w.switch
  obtain ⟨a,b,_⟩ := w.step l e
  rw [a]; exact g.flip b

theorem loop_letters (u : k+l < j-i) :
    (r.arcLoop i j).letters k l = r.letters (i+1+k) l := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
    rw [letters,letters,ih (by omega)]
    simp only [read,face,arcLoop,midIndex,if_neg (show k≠j-i by omega),
      if_neg (show k+1≠j-i by omega),Nat.add_assoc]

theorem Closing.word (w : r.Closing i j) :
    (r.arcLoop i j).word =
      r.letters (i+1) (j-(i+1)) ++ [r.read j (i+1)] := by
  have := w.dist
  change (r.arcLoop i j).letters 0 (j-i) = _
  conv => lhs; arg 3; rw [show j-i=j-(i+1)+1 by omega]
  rw [letters_split,loop_letters (by omega),Nat.zero_add,Nat.add_zero,
    show j-(i+1) = j-i-1 by omega,letters,letters]
  simp only [read,face,arcLoop,w.prev,show j-i-1+1=j-i by omega,finish_mid]

end Morgan.Bank.Road
