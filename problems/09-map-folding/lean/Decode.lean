import BasicWindows
import StampTemplates

/-! Arbitrary-size decoding of 3-CNF from the strip comparisons. -/

namespace ThreeRows.Stamps

private theorem prefix_valid {k : Nat} (ok : k = 2 ∨ k = 3) {r : Rank}
    (h : Local k r) (given : ∀ p ∈ (stampTest k).given, r p.1 < r p.2) :
    Realizes (stampTest k) r := by
  have bound : (stampTest k).size ≤ count k := by
    rcases ok with rfl | rfl <;> decide
  have edge (e : Arrow) (he : e ∈ (stampTest k).edges) : e ∈ arrows k := by
    unfold arrows
    exact List.mem_append_left _ (by simpa using he)
  refine ⟨?_, ?_, ?_, given, ?_⟩
  · intro i j hi hj ne eq
    exact ne (h.1 i (Nat.lt_of_lt_of_le hi bound) j (Nat.lt_of_lt_of_le hj bound) eq)
  · intro e he
    exact h.2.1.1 e (edge e he)
  · intro e he f hf p
    exact h.2.1.2 e (edge e he) f (edge f hf) p
  · simp [stampTest]

theorem two_gate {r : Rank} (h : Local 2 r) :
    r 1 < r 7 → r 5 < r 7 → False := by
  intro u v
  apply no_gate2 r
  apply prefix_valid (.inl rfl) h
  have h3 := h.2.2 3 (by decide) (by decide)
  have h6 := h.2.2 6 (by decide) (by decide)
  intro p hp
  have hp' : p ∈ [(0,3),(0,6),(1,7),(5,7)] := by
    change p ∈ ([(0,3),(0,6),(1,7),(5,7)] : List Pair).toArray at hp
    simpa using hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl <;> assumption

theorem three_gate {r : Rank} (h : Local 3 r) :
    ∃ j : Fin 3, r 11 < r (signal j.val) := by
  by_cases bad : ∃ j : Fin 3, r 11 < r (signal j.val)
  · exact bad
  exfalso
  have before (i : Fin 3) : r (signal i.val) < r 11 := by
    have not_high : ¬ r 11 < r (signal i.val) := fun hh => bad ⟨i,hh⟩
    have lt : signal i.val < count 3 := by unfold count signal; omega
    have ne : r (signal i.val) ≠ r 11 := by
      intro eq
      have := h.1 _ lt 11 (by decide) eq
      unfold signal at this
      omega
    omega
  apply no_gate3 r
  apply prefix_valid (.inr rfl) h
  have h3 := h.2.2 3 (by decide) (by decide)
  have h7 := h.2.2 7 (by decide) (by decide)
  have h10 := h.2.2 10 (by decide) (by decide)
  have h1 : r 1 < r 11 := before 0
  have h5 : r 5 < r 11 := before 1
  have h9 : r 9 < r 11 := before 2
  intro p hp
  have hp' : p ∈ [(0,3),(0,7),(0,10),(1,11),(5,11),(9,11)] := by
    change p ∈ ([(0,3),(0,7),(0,10),(1,11),(5,11),(9,11)] : List Pair).toArray at hp
    simpa using hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- A clause has three signed occurrences, with repetitions permitted. -/
structure Formula (t l : Nat) where
  name : Fin l → Fin 3 → Fin t
  positive : Fin l → Fin 3 → Bool

variable {t l : Nat}

def Models (f : Formula t l) (v : Fin t → Bool) :=
  ∀ j, ∃ i, v (f.name j i) = f.positive j i

def Satisfiable (f : Formula t l) := ∃ v, Models f v

def mark (p : Bool) := if p then 1 else 5

/-- The actual clause rank is R minus the local, reflected rank b. -/
def Tests (f : Formula t l) (R : Nat) (a : Fin t → Rank) (b : Fin l → Rank) :=
  (∀ i j, R < a i 7 + b j 11) ∧
  ∀ j i, a (f.name j i) (mark (f.positive j i)) + b j (signal i.val) < R

theorem decode_assignment (f : Formula t l) {R : Nat} {a : Fin t → Rank} {b : Fin l → Rank}
    (va : ∀ i, Local 2 (a i)) (cb : ∀ j, Local 3 (b j)) (ord : Tests f R a b) :
    Models f (fun i => decide (a i 1 < a i 7)) := by
  intro j
  obtain ⟨i, hi⟩ := three_gate (cb j)
  refine ⟨i, ?_⟩
  have linked := ord.2 j i
  have thresholds := ord.1 (f.name j i) j
  have h := two_gate (va (f.name j i))
  cases hp : f.positive j i
  · rw [hp] at linked
    change a (f.name j i) 5 + b j (signal i.val) < R at linked
    exact decide_eq_false (fun p => h p (by omega))
  · rw [hp] at linked
    change a (f.name j i) 1 + b j (signal i.val) < R at linked
    exact decide_eq_true (by omega)

theorem decode_tests (f : Formula t l) {R : Nat} {a : Fin t → Rank} {b : Fin l → Rank}
    (va : ∀ i, Local 2 (a i)) (cb : ∀ j, Local 3 (b j)) (ord : Tests f R a b) :
    Satisfiable f :=
  ⟨_,decode_assignment f va cb ord⟩

end ThreeRows.Stamps
