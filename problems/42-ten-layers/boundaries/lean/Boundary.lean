import Std

/- The local implication behind the certificate. Wires are numbered from
   zero. A matching is an involution, including its fixed points. -/
namespace Boundary

abbrev Word (n : Nat) := Fin n → Nat

structure Layer (n : Nat) where
  mate : Fin n → Fin n
  twice (i : Fin n) : mate (mate i) = i

variable {n : Nat}

def Layer.run (M : Layer n) (x : Word n) (i : Fin n) : Nat :=
  if i.val < (M.mate i).val then min (x i) (x (M.mate i))
  else max (x i) (x (M.mate i))

def Ordered (x y : Word n) : Prop := ∀ i, x i ≤ y i

def level (k : Nat) (i : Fin n) : Nat := if i.val < k then 0 else 1

def Layer.uses (M : Layer n) (k : Nat) : Prop :=
  ∃ i : Fin n, i.val + 1 = k ∧ (M.mate i).val = k

theorem conserve (M : Layer n) (x : Word n) (i : Fin n) :
    M.run x i + M.run x (M.mate i) = x i + x (M.mate i) := by
  unfold Layer.run
  rw [M.twice i]
  by_cases h : i = M.mate i
  · rw [← h]
    simp
  · have neq : i.val ≠ (M.mate i).val := fun e => h (Fin.ext e)
    split <;> split <;> omega

theorem preserve (M : Layer n) {x y : Word n} (h : Ordered x y) :
    Ordered (M.run x) (M.run y) := by
  intro i
  have a := h i
  have b := h (M.mate i)
  unfold Layer.run
  split <;> omega

theorem independent (M : Layer n) (k : Nat) :
    M.uses k → ¬ M.uses (k+1) := by
  rintro ⟨i, h, u⟩ ⟨j, v, w⟩
  have p : M.mate i = j := Fin.ext (by omega)
  rw [← p, M.twice] at w
  omega

theorem transition (i j : Fin n) (k : Nat)
    (h : level (k+1) i + level (k+1) j < level k i + level k j) :
    i.val = k ∨ j.val = k := by
  have s : ∀ t : Fin n, t.val ≠ k → level (k+1) t = level k t := by
    intro t ht
    unfold level
    split <;> split <;> omega
  by_cases hi : i.val = k
  · exact Or.inl hi
  right
  by_cases hj : j.val = k
  · exact hj
  rw [s i hi, s j hj] at h
  omega

/- The middle words may be reached by any prefix. Only the cut values
   and their four required sorted outputs enter this assertion. -/
structure Test (n : Nat) where
  a : Fin n
  b : Fin n
  k : Nat
  positive : 0 < k
  bot : Word n
  x : Word n
  y : Word n
  top : Word n
  apart : x a ≠ y a
  same (i : Fin n) : i ≠ a → i ≠ b → x i = y i
  bx : Ordered bot x
  by' : Ordered bot y
  xt : Ordered x top
  yt : Ordered y top

structure Solves (M N : Layer n) (s : Test n) : Prop where
  bot : N.run (M.run s.bot) = level (s.k + 1)
  x : N.run (M.run s.x) = level s.k
  y : N.run (M.run s.y) = level s.k
  top : N.run (M.run s.top) = level (s.k - 1)

theorem first_or_last (M N : Layer n) (s : Test n) (h : Solves M N s) :
    M.mate s.a = s.b ∨ N.uses s.k := by
  by_cases collapsed : M.run s.x = M.run s.y
  · left
    have eq := conserve M s.x s.a
    rw [collapsed, conserve] at eq
    have dif := s.apart
    by_cases fixed : M.mate s.a = s.a
    · rw [fixed] at eq
      omega
    by_cases ready : M.mate s.a = s.b
    · exact ready
    rw [s.same _ fixed ready] at eq
    omega
  right
  obtain ⟨i, hi⟩ : ∃ i, M.run s.x i ≠ M.run s.y i := by
    apply Classical.byContradiction
    intro hn
    exact collapsed (funext fun i => Classical.byContradiction fun hn' => hn ⟨i, hn'⟩)
  let j := N.mate i
  have sum (u : Word n) (k : Nat) (p : N.run (M.run u) = level k) :
      M.run u i + M.run u j = level k i + level k j := by
    rw [← p]
    exact (conserve N (M.run u) i).symm
  have a := sum _ _ h.bot
  have b := sum _ _ h.x
  have c := sum _ _ h.y
  have d := sum _ _ h.top
  have lo := preserve M s.bx
  have low := preserve M s.by'
  have up := preserve M s.xt
  have high := preserve M s.yt
  have l1 := lo i
  have l2 := lo j
  have l3 := low i
  have l4 := low j
  have h1 := up i
  have h2 := up j
  have h3 := high i
  have h4 := high j
  have eq1 := transition i j s.k (by omega)
  have eq2 := transition i j (s.k-1) (by
    rw [Nat.sub_add_cancel s.positive]
    omega)
  have pos := s.positive
  by_cases e : i.val = s.k
  · refine ⟨j, by omega, ?_⟩
    change (N.mate (N.mate i)).val = s.k
    rw [N.twice, e]
  · exact ⟨i, by omega, show j.val = s.k by omega⟩

theorem conflict (M N : Layer n) (s t : Test n)
    (hs : Solves M N s) (ht : Solves M N t)
    (port : s.a = t.a) (different : s.b ≠ t.b) :
    N.uses s.k ∨ N.uses t.k := by
  rcases first_or_last M N s hs with h | h
  · rcases first_or_last M N t ht with g | g
    · rw [port, g] at h
      exact False.elim (different h.symm)
    · exact Or.inr g
  · exact Or.inl h

end Boundary
