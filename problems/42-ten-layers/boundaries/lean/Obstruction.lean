import Boundary

/- The 18-wire obstruction, with indices 0 through 17 in Lean.
   The k-th boundary joins k-1 to k. -/
namespace Boundary

variable {n : Nat}

theorem fixed (M : Layer n) (x : Word n)
    (h : ∀ i j, M.mate i = j → i.val < j.val → x i ≤ x j) :
    M.run x = x := by
  funext i
  unfold Layer.run
  split
  · exact Nat.min_eq_left (h _ _ rfl (by assumption))
  · by_cases eq : i = M.mate i
    · rw [← eq]
      simp
    · have ne : i.val ≠ (M.mate i).val := fun e => eq (Fin.ext e)
      exact Nat.max_eq_left (h _ _ (M.twice i) (by omega))

def adjacent (k : Nat) (i : Fin n) : Nat :=
  if i.val + 1 = k then 1 else if i.val = k then 0 else level k i

theorem adj_inv {k : Nat} {i j : Fin n} (lt : i.val < j.val)
    (inv : adjacent k j < adjacent k i) : i.val + 1 = k ∧ j.val = k := by
  unfold adjacent level at inv
  split at inv <;> split at inv <;> try omega
  all_goals repeat first | split at inv | omega

theorem adj_fixed (M : Layer n) (k : Nat) (avoid : ¬ M.uses k) :
    M.run (adjacent k) = adjacent k := by
  apply fixed
  intro i j eq lt
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨p, q⟩ := adj_inv lt bad
  exact avoid ⟨i, p, eq.symm ▸ q⟩

theorem required (M N : Layer n) (k : Nat) (lt : k < n)
    (h : N.run (M.run (adjacent k)) = level k) : M.uses k ∨ N.uses k := by
  by_cases a : M.uses k
  · exact Or.inl a
  by_cases b : N.uses k
  · exact Or.inr b
  rw [adj_fixed M k a, adj_fixed N k b] at h
  have e := congrFun h ⟨k, lt⟩
  simp [adjacent, level] at e

def lowEnd (i : Fin 18) : Nat := if i.val = 1 ∨ i.val = 3 then 0 else 1
def highEnd (i : Fin 18) : Nat :=
  if i.val = 13 ∨ i.val = 15 ∨ i.val = 17 then 1 else 0

theorem port (M : Layer n) {k : Nat} (a b : Fin n) (ha : a.val + 1 = k)
    (hb : b.val = k) (u : M.uses k) : M.mate a = b := by
  obtain ⟨i, ai, bi⟩ := u
  have e : a = i := Fin.ext (by omega)
  exact e.symm ▸ (Fin.ext (bi.trans hb.symm))

theorem no_pair (M N : Layer 18)
    (simple : ∀ k, 3 ≤ k → k ≤ 14 → N.run (M.run (adjacent k)) = level k)
    (left : N.run (M.run lowEnd) = level 2)
    (right : N.run (M.run highEnd) = level 15) : False := by
  have edge : ∀ k, 3 ≤ k → k ≤ 14 → M.uses k ∨ N.uses k :=
    fun k hk he => required M N k (by omega) (simple k hk he)
  have beginLeft : M.uses 3 := by
    rcases edge 3 (by decide) (by decide) with h | h
    · exact h
    have f := (edge 4 (by decide) (by decide)).resolve_right (independent N 3 h)
    have a := port M 3 4 (by decide) (by decide) f
    have b := port N 2 3 (by decide) (by decide) h
    have x : M.run lowEnd 3 = 0 := by rw [Layer.run, a]; decide
    have y : N.run (M.run lowEnd) 2 = 0 := by
      rw [Layer.run, b, x, if_pos (by decide), Nat.min_eq_right (Nat.zero_le _)]
    rw [left] at y
    exact False.elim ((by decide : level (n := 18) 2 2 ≠ 0) y)
  have extend : ∀ k, 3 ≤ k → k ≤ 11 → M.uses k → M.uses (k+2) := by
    intro k lo hi e
    have a := (edge (k+1) (by omega) (by omega)).resolve_left (independent M k e)
    exact (edge (k+2) (by omega) (by omega)).resolve_right (independent N (k+1) a)
  have e5 := extend 3 (by decide) (by decide) beginLeft
  have e7 := extend 5 (by decide) (by decide) e5
  have e9 := extend 7 (by decide) (by decide) e7
  have e11 := extend 9 (by decide) (by decide) e9
  have e13 := extend 11 (by decide) (by decide) e11
  have e14 := (edge 14 (by decide) (by decide)).resolve_left (independent M 13 e13)
  have a := port M 12 13 (by decide) (by decide) e13
  have b := port N 13 14 (by decide) (by decide) e14
  have x : M.run highEnd 13 = 1 := by
    have c : M.mate 13 = 12 := by rw [← a, M.twice]
    rw [Layer.run, c]
    decide
  have y := conserve N (M.run highEnd) 13
  rw [right, b, x] at y
  change 0 = 1 + M.run highEnd 14 at y
  omega

def permitted (i j : Fin 18) : Prop :=
  i.val + 2 ≤ j.val ∧ (i.val ≠ 0 ∨ j.val ≠ 3) ∧ (i.val ≠ 13 ∨ j.val ≠ 16)

def FilterRow (M : Layer 18) : Prop :=
  ∀ i j, M.mate i = j → i.val < j.val → permitted i j

def runPrefix : List (Layer 18) → Word 18 → Word 18
  | [], w => w
  | m :: ms, w => runPrefix ms (m.run w)

theorem remains (ms : List (Layer 18)) (safe : ∀ m ∈ ms, FilterRow m) (w : Word 18)
    (h : ∀ i j, permitted i j → w i ≤ w j) : runPrefix ms w = w := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have pass : m.run w = w :=
      fixed m w fun i j e lt => h _ _ (safe m (by simp) i j e lt)
    rw [runPrefix, pass, ih (fun a ha => safe a (by simp [ha]))]

def binary (w : Word 18) : Prop := ∀ i, w i ≤ 1
def zeros (w : Word 18) : Nat :=
  ((List.finRange 18).filter (fun i => w i == 0)).length

theorem no_two_after_filter (ms : List (Layer 18))
    (safe : ∀ m ∈ ms, FilterRow m) (M N : Layer 18) :
    ¬ (∀ x : Word 18, binary x → N.run (M.run (runPrefix ms x)) = level (zeros x)) := by
  intro sorted
  apply no_pair M N
  · intro k lo hi
    have h : binary (adjacent k) := by
      intro i
      unfold adjacent level
      repeat first | split | omega
    have eq : zeros (adjacent k) = k := by
      have all : ∀ a : Fin 15, 3 ≤ a.val → zeros (adjacent a.val) = a.val := by decide
      exact all ⟨k, by omega⟩ lo
    have ok : ∀ i j : Fin 18, permitted i j → adjacent k i ≤ adjacent k j := by
      intro i j p
      unfold permitted at p
      apply Nat.le_of_not_lt
      intro wrong
      have t := adj_inv (k := k) (i := i) (j := j) (by omega) wrong
      omega
    have e := sorted _ h
    rwa [remains ms safe _ ok, eq] at e
  · have h : binary lowEnd := by intro i; unfold lowEnd; split <;> omega
    have eq : zeros lowEnd = 2 := by decide
    have ok : ∀ i j, permitted i j → lowEnd i ≤ lowEnd j := by
      intro i j p
      unfold permitted at p
      unfold lowEnd
      split <;> split <;> omega
    have e := sorted _ h
    rwa [remains ms safe _ ok, eq] at e
  · have h : binary highEnd := by intro i; unfold highEnd; split <;> omega
    have eq : zeros highEnd = 15 := by decide
    have ok : ∀ i j, permitted i j → highEnd i ≤ highEnd j := by
      intro i j p
      unfold permitted at p
      unfold highEnd
      split <;> split <;> omega
    have e := sorted _ h
    rwa [remains ms safe _ ok, eq] at e

end Boundary
