import Std

/-!
Two rows of tetrahedra. A row is a Bool, a column a natural number.
The list of a traversal has a proof of both its steps and its coverage.
No orientation decisions are read from a certificate.
-/
namespace RimLadders

abbrev Cell := Nat × Bool

def step (u v : Cell) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ u.1 + 1 = v.1)

/-- A nonempty list with prescribed first and last cells. -/
inductive Walk : Cell → Cell → List Cell → Prop
  | one (u) : Walk u u [u]
  | cons {u v w t} : step u v → Walk v w t → Walk u w (u :: t)

def cells (j : Nat) : Nat → List Cell
  | 0 => []
  | n+1 => (j,false) :: (j,true) :: cells (j+1) n

def route (j : Nat) (a : Bool) : Nat → List Cell
  | 0 => []
  | n+1 => (j,a) :: (j,!a) :: route (j+1) (!a) n

def finish (a : Bool) (n : Nat) : Bool :=
  if n % 2 = 0 then a else !a

theorem flipRow (a : Bool) (n : Nat) : finish (!a) n = finish a (n+1) := by
  unfold finish
  split <;> split <;> simp <;> omega

theorem member {j n i : Nat} {b : Bool} : (i,b) ∈ cells j n ↔ j ≤ i ∧ i < j+n := by
  induction n generalizing j with
  | zero => simp [cells] <;> omega
  | succ n ih =>
    simp only [cells,List.mem_cons,Prod.mk.injEq,ih]
    cases b <;> simp <;> omega

theorem unique (j n : Nat) : (cells j n).Nodup := by
  induction n generalizing j with
  | zero => exact List.nodup_nil
  | succ n ih =>
    simp [cells,List.nodup_cons,member,ih] <;> omega

theorem covers (j n : Nat) (a : Bool) : (route j a n).Perm (cells j n) := by
  induction n generalizing j a with
  | zero => exact List.Perm.nil
  | succ n ih =>
    rw [route, cells]
    have p := List.Perm.cons (j,a) (List.Perm.cons (j,!a) (ih (j+1) (!a)))
    cases a
    · exact p
    · exact p.trans (.swap _ _ _)

theorem span (j n : Nat) (a : Bool) :
    Walk (j,a) (j+n,finish a (n+1)) (route j a (n+1)) := by
  have vertical : step (j,a) (j,!a) := .inl ⟨rfl, by cases a <;> simp⟩
  rw [route]
  apply Walk.cons vertical
  induction n generalizing a j with
  | zero =>
    simp [finish,route]
    exact Walk.one _
  | succ n ih =>
    have hor : step (j,!a) (j+1,!a) := .inr ⟨rfl,rfl⟩
    have v : step (j+1,!a) (j+1,!(!a)) :=
      .inl ⟨rfl, by cases a <;> simp⟩
    rw [route, ← flipRow a (n+1), show j+(n+1) = j+1+n by omega]
    exact Walk.cons hor (Walk.cons v (ih _ _ v))

theorem traversal (j n : Nat) (a : Bool) :
    Walk (j,a) (j+n,finish a (n+1)) (route j a (n+1)) ∧
    (route j a (n+1)).Nodup ∧
    ∀ (i : Nat) (b : Bool), (i,b) ∈ route j a (n+1) ↔ j ≤ i ∧ i < j+(n+1) := by
  have p := covers j (n+1) a
  exact ⟨span j n a, p.nodup_iff.mpr (unique j (n+1)),
    fun _ _ => p.mem_iff.trans member⟩

/-- Crossing two adjacent ordinary columns leaves the row unchanged.
Replacing the two by one of the four-cell paths changes the row.
The untouched suffix now ends at the required upper contact. -/
theorem rowChange {n left right : Nat} (h : n = left + 2 + right)
    (odd : n % 2 = 1) (a : Bool) :
    finish (!(finish a left)) right = a := by
  have v : left % 2 = 0 ↔ right % 2 = 1 := by omega
  have w : left % 2 = 1 ↔ right % 2 = 0 := by omega
  unfold finish
  split <;> split <;> simp <;> omega

/-- At the joint of two odd bands the upper edge is traversed, and
the whole traversal goes from the lower row to the lower row. -/
theorem oddJoin {s t : Nat} (u : s % 2 = 1) (v : t % 2 = 1) :
    finish true s = false ∧ finish true (s+t) = true := by
  simp [finish, u, show (s + t) % 2 = 0 by omega]

theorem tailLength {t h : Nat} (v : h < t) :
    let m := t-h
    let k := if m%2 = 0 then m-1 else m
    1 ≤ k ∧ k%2 = 1 ∧ finish false k = true ∧ (k ≠ m → 2 ≤ m) := by
  dsimp [finish]
  split <;> simp <;> omega

/-- Options for an unprotected pair of bands. -/
theorem ordinaryPair {s t : Nat} (u : 1 ≤ s) (v : 1 ≤ t) :
    (2 ≤ s ∧ finish true s = true) ∨ (2 ≤ t ∧ finish true t = true) ∨
    (finish true s = false ∧ finish true (s+t) = true) := by
  by_cases a : s % 2 = 0
  · exact .inl ⟨by omega, by simp [finish,a]⟩
  by_cases b : t % 2 = 0
  · exact .inr (.inl ⟨by omega, by simp [finish,b]⟩)
  exact .inr (.inr (oddJoin (by omega) (by omega)))

theorem spareBand {t : Nat} (u : 1 ≤ t) :
    t = 1 ∨ (2 ≤ t ∧ finish true t = true) ∨
             (3 ≤ t ∧ finish true (t-1) = true) := by
  by_cases a : t % 2 = 0
  · exact .inr (.inl ⟨by omega, by simp [finish,a]⟩)
  by_cases b : t = 1
  · exact .inl b
  exact .inr (.inr ⟨by omega, by simp [finish, show (t-1)%2 = 0 by omega]⟩)

#print axioms traversal
#print axioms rowChange
#print axioms tailLength
#print axioms ordinaryPair
#print axioms spareBand
end RimLadders
