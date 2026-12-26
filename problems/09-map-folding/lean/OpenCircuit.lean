import CircuitWork

/-! Split the first column of a circuit into two nested copies whose
respective horizontal hinges are on opposite pages. -/
namespace Morgan.Bank.Road
open Arches Sweep

def reprAt (r : Road) (i : Nat) := if i=r.len then 0 else i

def separate (r : Road) : Road :=
  ⟨r.len,fun i b => twin (r.wall i b) (decide (i=r.len)) b,r.dir⟩

variable {r : Road} {i j k : Nat} {a b : Bool}

theorem Circuit.repr_bound (c : r.Circuit) (l : i ≤ r.len) : r.reprAt i < r.len := by
  have := c.pos
  unfold reprAt
  split <;> omega

theorem Circuit.repr_wall (c : r.Circuit) (i : Nat) : r.wall (r.reprAt i) = r.wall i := by
  unfold reprAt
  split
  next e => rw [e,c.lastWall]
  rfl

theorem Circuit.identical (c : r.Circuit) (l : i ≤ r.len) (u : j ≤ r.len)
    (e : r.wall i a = r.wall j b) :
    r.reprAt i=r.reprAt j ∧ a=b := by
  apply c.unique (c.repr_bound l) (c.repr_bound u)
  rwa [c.repr_wall,c.repr_wall]

theorem Circuit.same_column (c : r.Circuit) (l : i ≤ r.len) :
    r.wall i false ≠ r.wall i true :=
  fun e => Bool.false_ne_true (c.identical l l e).2

theorem Circuit.separate_ne (c : r.Circuit) (l : i ≤ r.len) (u : j ≤ r.len)
    (e : r.separate.wall i a = r.separate.wall j b) : i=j ∧ a=b := by
  have m : r.wall i a = r.wall j b := twin_eq e
  obtain ⟨w,rfl⟩ := c.identical l u m
  simp only [separate,m] at e
  have x : decide (i=r.len) = decide (j=r.len) := by
    by_cases h : decide (i=r.len) = decide (j=r.len)
    · exact h
    have t : decide (j=r.len) = !decide (i=r.len) := by
      revert h
      cases decide (i=r.len) <;> cases decide (j=r.len) <;> decide
    rw [t] at e
    exact (twin_ne _ _ _ e).elim
  unfold reprAt at w
  simp only [decide_eq_decide] at x
  split at w <;> split at w <;> exact ⟨by omega,rfl⟩

theorem Circuit.separate_seam (c : r.Circuit) (l : i ≤ r.len) (u : j ≤ r.len)
    (e : i ≠ j) : Apart (r.separate.wall i false) (r.separate.wall i true)
      (r.separate.wall j false) (r.separate.wall j true) := by
  by_cases x : r.reprAt i = r.reprAt j
  · have m : r.wall j = r.wall i := by rw [← c.repr_wall j,← x,c.repr_wall i]
    have ne : decide (j=r.len) = !decide (i=r.len) := by
      unfold reprAt at x
      by_cases u : i=r.len
      · have v : j≠r.len := by omega
        simp [u,v]
      have v : j=r.len := by split at x <;> split at x <;> omega
      simp [u,v]
    simp only [separate,m,ne]
    exact double_wall (c.same_column l) _
  have f := c.seam (c.repr_bound l) (c.repr_bound u) x
  rw [c.repr_wall,c.repr_wall] at f
  apply twin_apart f <;> exact fun z => x (c.identical l u z).1

theorem Circuit.separate_along (c : r.Circuit) (l : i < r.len) (u : j < r.len)
    (p : i%2=j%2) (e : i ≠ j ∨ a ≠ b) :
    Apart (r.separate.wall i a) (r.separate.wall (i+1) a)
      (r.separate.wall j b) (r.separate.wall (j+1) b) := by
  have ne (k t : Nat) (h : k=i ∨ k=i+1) (v : t=j ∨ t=j+1) : r.wall k a ≠ r.wall t b := by
    intro z
    obtain ⟨q,d⟩ := c.identical (i:=k) (j:=t) (by omega) (by omega) z
    have w := e.resolve_right (by simp [d])
    have := c.even
    unfold reprAt at q
    split at q <;> split at q <;> omega
  apply twin_apart (c.along l u p e) <;> apply ne <;> omega

theorem Circuit.separate_face (c : r.Circuit) (l : i ≤ r.len) :
    r.separate.face i = r.face i := by
  simp [face,separate,twin_lt (c.same_column l).symm]

theorem Circuit.opened (c : r.Circuit) : r.separate.Good := by
  refine ⟨fun u v e => c.separate_ne u v e,fun u v e => c.separate_seam u v e,
    fun u v p e => c.separate_along u v p e,?_⟩
  intro i l
  change i < r.len at l
  unfold side
  rw [c.separate_face (show i+1≤r.len from l),c.separate_face (Nat.le_of_lt l)]
  exact c.flip l

theorem Circuit.same_read (c : r.Circuit) (l : i < r.len) :
    r.separate.read i (i+1) = r.read i (i+1) := by
  unfold read
  rw [c.separate_face (Nat.le_of_lt l)]
  simp only [separate,twin_lt (c.diff (a:=false) l).symm]

theorem Circuit.same_letters (c : r.Circuit) (l : i+k ≤ r.len) :
    r.separate.letters i k = r.letters i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [letters,letters,c.same_read (by omega),ih (by omega)]

theorem Circuit.same_word (c : r.Circuit) : r.separate.word = r.word :=
  c.same_letters (by change 0+r.len ≤ r.len; omega)

end Morgan.Bank.Road
