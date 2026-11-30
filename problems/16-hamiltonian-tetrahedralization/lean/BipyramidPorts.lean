import Std

namespace BipyramidPorts

abbrev Node := Nat × Nat

def productLE (u v : Node) : Prop := u.1 ≤ v.1 ∧ u.2 ≤ v.2

def unitStep (u v : Node) : Prop :=
  v = (u.1+1, u.2) ∨ v = (u.1, u.2+1)

/-- At time k, the walk climbs to row j, crosses it, then climbs the last column. -/
def row (s j k : Nat) : Node :=
  if k ≤ j then (0,k)
  else if k ≤ j+s then (k-j,j)
  else (s,k-s)

def col (t i k : Nat) : Node := (row t i k).swap

def Walk (s t : Nat) (w : Nat → Node) : Prop :=
  w 0 = (0,0) ∧ w (s+t) = (s,t) ∧ ∀ k, k < s+t → unitStep (w k) (w (k+1))

private theorem rowWalk (s t j : Nat) (hj : j ≤ t) : Walk s t (row s j) := by
  refine ⟨by simp [row], ?_, ?_⟩
  · simp only [row]
    split <;> first | (split <;> simp_all <;> omega) | (simp_all <;> omega)
  · intro k _
    unfold unitStep row
    split <;> split <;> simp_all <;> (repeat' split) <;> simp_all <;> omega

private theorem colWalk (s t i : Nat) (hi : i ≤ s) : Walk s t (col t i) := by
  obtain ⟨a,b,c⟩ := rowWalk t s i hi
  refine ⟨by simp [col,a], by simpa [col,Nat.add_comm] using congrArg Prod.swap b, ?_⟩
  intro k hk
  rcases c k (by omega) with h | h
  · right; simp [col,h]
  · left; simp [col,h]

/-- Both unit steps adjacent to time k increase the same coordinate. -/
def straight (w : Nat → Node) (k : Nat) : Prop :=
  let u := w (k-1)
  let v := w k
  let z := w (k+1)
  (v = (u.1+1,u.2) ∧ z = (v.1+1,v.2)) ∨
  (v = (u.1,u.2+1) ∧ z = (v.1,v.2+1))

private theorem rowStraight {s i j : Nat} (h : 0 < i) (h' : i < s) :
    row s j (j+i) = (i,j) ∧ straight (row s j) (j+i) := by
  constructor
  · simp [row, show ¬j+i ≤ j by omega, show j+i ≤ j+s by omega] <;> omega
  · left
    simp only [row]
    repeat' split
    all_goals simp_all <;> omega

private theorem colStraight {t i j : Nat} (h : 0 < j) (h' : j < t) :
    col t i (i+j) = (i,j) ∧ straight (col t i) (i+j) := by
  obtain ⟨a,b⟩ := rowStraight (j := i) h h'
  constructor
  · simp [col,a]
  · rcases b with ⟨b,c⟩ | ⟨b,c⟩
    · right; constructor <;> simp only [col, c, b, Prod.swap, Prod.fst, Prod.snd]
    · left; constructor <;> simp only [col, c, b, Prod.swap, Prod.fst, Prod.snd]

private theorem comparable_row {s i j : Nat} (hi : i ≤ s) (k : Nat) :
    productLE (row s j k) (i,j) ∨ productLE (i,j) (row s j k) := by
  unfold productLE row
  repeat' split
  all_goals simp_all <;> omega

private theorem comparable_col {t i j : Nat} (hj : j ≤ t) (k : Nat) :
    productLE (col t i k) (i,j) ∨ productLE (i,j) (col t i k) := by
  rcases comparable_row (j := i) hj k with h | h
  · exact Or.inl ⟨h.2,h.1⟩
  · exact Or.inr ⟨h.2,h.1⟩

/-- The forbidden nodes lie in the rectangle and form a product-order antichain.
The witness moves one lattice step at a time for precisely s+t steps. -/
theorem gridRoute (s t : Nat) (hs : 0 < s) (ht : 0 < t) (size : 3 ≤ s+t)
    (F : Node → Prop) (bounds : ∀ p, F p → p.1 ≤ s ∧ p.2 ≤ t)
    (anti : ∀ p q, F p → F q → productLE p q → p = q)
    (start : ¬F (0,0)) (finish : ¬F (s,t)) :
    ∃ w, Walk s t w ∧
      ((∀ k, k ≤ s+t → ¬F (w k)) ∨
       ∃ k, 0 < k ∧ k < s+t ∧ F (w k) ∧ straight w k ∧
         ∀ l, l ≤ s+t → F (w l) → w l = w k) := by
  classical
  by_cases innerX : ∃ i j, F (i,j) ∧ 0 < i ∧ i < s
  · obtain ⟨i,j,f,lo,hi⟩ := innerX
    obtain ⟨_,hj⟩ := bounds _ f
    change j ≤ t at hj
    obtain ⟨hit,st⟩ := rowStraight (j := j) lo hi
    refine ⟨row s j,rowWalk _ _ _ hj,Or.inr ⟨j+i,by omega,by omega,by rwa [hit],st,?_⟩⟩
    intro l _ fl
    rw [hit]
    rcases comparable_row (j := j) (Nat.le_of_lt hi) l with c | c
    · exact anti _ _ fl f c
    · exact (anti _ _ f fl c).symm
  by_cases innerY : ∃ i j, F (i,j) ∧ 0 < j ∧ j < t
  · obtain ⟨i,j,f,lo,hi⟩ := innerY
    obtain ⟨hi',_⟩ := bounds _ f
    change i ≤ s at hi'
    obtain ⟨hit,st⟩ := colStraight (i := i) lo hi
    refine ⟨col t i,colWalk _ _ _ hi',Or.inr ⟨i+j,by omega,by omega,by rwa [hit],st,?_⟩⟩
    intro l _ fl
    rw [hit]
    rcases comparable_col (i := i) (Nat.le_of_lt hi) l with c | c
    · exact anti _ _ fl f c
    · exact (anti _ _ f fl c).symm
  have corner {x y} (f : F (x,y)) : (x = s ∧ y = 0) ∨ (x = 0 ∧ y = t) := by
    obtain ⟨hx,hy⟩ := bounds _ f
    change x ≤ s at hx
    change y ≤ t at hy
    have ix : ¬(0 < x ∧ x < s) := fun h => innerX ⟨x,y,f,h⟩
    have iy : ¬(0 < y ∧ y < t) := fun h => innerY ⟨x,y,f,h⟩
    have ns : ¬(x = 0 ∧ y = 0) := by rintro ⟨rfl,rfl⟩; exact start f
    have nf : ¬(x = s ∧ y = t) := by rintro ⟨rfl,rfl⟩; exact finish f
    omega
  by_cases h : 1 < t
  · refine ⟨row s 1,rowWalk _ _ _ (by omega),Or.inl ?_⟩
    intro k _ f
    have c := @corner (row s 1 k).1 (row s 1 k).2 f
    by_cases a : k ≤ 1 <;> by_cases b : k ≤ 1+s <;> simp [row,a,b] at c <;> omega
  · refine ⟨col t 1,colWalk _ _ _ (by omega),Or.inl ?_⟩
    intro k _ f
    have c := @corner (col t 1 k).1 (col t 1 k).2 f
    by_cases a : k ≤ 1 <;> by_cases b : k ≤ 1+t <;> simp [col,row,a,b] at c <;> omega

#print axioms gridRoute

end BipyramidPorts
