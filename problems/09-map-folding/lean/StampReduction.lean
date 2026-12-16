import StampCombine

namespace ThreeRows.Stamps

variable {t l n k : Nat}

private theorem high {D : Nat} (b : Rows n) (i : Fin n) (x : Nat)
    (h : count k - 4 ≤ b i x) : D < pack k D b i x := by
  simp only [pack, if_neg (Nat.not_lt_of_ge h)]
  omega

private theorem low {D : Nat} (b : Rows n) (i : Fin n) (x : Nat)
    (hk : k ≤ 3) (h : b i x < count k - 4) : pack k D b i x ≤ 20*n := by
  simp only [pack, if_pos h]
  unfold count at h
  omega

private theorem vdata : ∀ p : Bool,
    count 2 - 4 ≤ vrank p 7 ∧ vrank p (mark p) < count 2 - 4 := by decide +kernel

private theorem cdata : ∀ p : Fin 3,
    count 3 - 4 ≤ crank p 11 ∧
      ∀ i : Fin 3, i ≠ p → crank p (signal i.val) < count 3 - 4 := by decide +kernel

theorem complete_packed (f : Formula t l) (v : Fin t → Bool) (satisfied : Models f v) :
    ∃ b, Solution f (top t l) 0 (pack 2 (middle t l) (fun i => vrank (v i))) b := by
  let pick (j : Fin l) := Classical.choose (satisfied j)
  have true_lit (j : Fin l) : v (f.name j (pick j)) = f.positive j (pick j) :=
    Classical.choose_spec (satisfied j)
  let u : Rows t := fun i => vrank (v i)
  let w : Rows l := fun j => crank (pick j)
  let a := pack 2 (middle t l) u
  let b := pack 3 (middle t l) w
  have va : Bank 2 (middle t l) a :=
    packed_bank (s := fun i => (v i).toNat) (by decide)
      (by unfold middle; omega) (fun i => variable_templates (v i))
  have cb : Bank 3 (middle t l) b :=
    packed_bank (s := fun j => (pick j).val) (by decide)
      (by unfold middle; omega) (fun j => clause_templates (pick j))
  refine ⟨b, join_banks va cb ?_⟩
  constructor
  · intro i j
    have left : middle t l < a i 7 := high (k := 2) u i 7 (vdata (v i)).1
    have right : middle t l < b j 11 := high (k := 3) w j 11 (cdata (pick j)).1
    simp only [middle, top] at *
    omega
  · intro j i
    have ia : mark (f.positive j i) < 10 := by unfold mark; split <;> decide
    have ib : signal i.val < 14 := by unfold signal; omega
    by_cases chosen : i = pick j
    · subst i
      have sa : a (f.name j (pick j)) (mark (f.positive j (pick j))) ≤ 20*t := by
        rw [← true_lit]
        exact low (k := 2) u _ _ (by decide) (vdata _).2
      have sb := cb.bounds j (signal (pick j).val) ib
      simp only [middle, top] at *
      omega
    · have sa := va.bounds (f.name j i) _ ia
      have sb : b j (signal i.val) ≤ 20*l :=
        low (k := 3) w _ _ (by decide) ((cdata (pick j)).2 i chosen)
      simp only [middle, top] at *
      omega

theorem complete_spaced (f : Formula t l) (v : Fin t → Bool) (satisfied : Models f v) :
    ∃ R z a b, Solution f R z a b ∧
      (∀ i, a i 1 < a i 7 ↔ v i = true) ∧
      ∀ i, v i = true → a i 9 < a i 6 ∧ a i 6 + 1 = a i 7 ∧
        a i 7 + 1 = a i 8 ∧ a i 8 + 1 = a i 5 := by
  obtain ⟨b,sol⟩ := complete_packed f v satisfied
  let u : Rows t := fun i => vrank (v i)
  let a := pack 2 (middle t l) u
  have signals (i : Fin t) : a i 1 < a i 7 ↔ v i = true := by
    have one : u i 1 = if v i then 3 else 9 := by
      dsimp only [u]
      cases v i <;> decide
    have seven : u i 7 = 7 := by
      dsimp only [u]
      cases v i <;> decide
    simp only [a,pack,one,seven,count]
    cases v i <;> simp [middle] <;> omega
  have spaced (i : Fin t) (hi : v i = true) :
      a i 9 < a i 6 ∧ a i 6 + 1 = a i 7 ∧
        a i 7 + 1 = a i 8 ∧ a i 8 + 1 = a i 5 := by
    have n : u i 9 = 5 ∧ u i 6 = 6 ∧ u i 7 = 7 ∧ u i 8 = 8 ∧ u i 5 = 9 := by
      dsimp only [u]
      rw [hi]
      decide
    obtain ⟨p,q,r,s,w⟩ := n
    simp [a,pack,p,q,r,s,w,count,middle] <;> omega
  exact ⟨top t l,0,a,b,sol,signals,spaced⟩

theorem complete_at (f : Formula t l) (v : Fin t → Bool) (satisfied : Models f v) :
    ∃ R z a b, Solution f R z a b ∧ ∀ i, a i 1 < a i 7 ↔ v i = true := by
  obtain ⟨R,z,a,b,h,d,_⟩ := complete_spaced f v satisfied
  exact ⟨R,z,a,b,h,d⟩

theorem complete (f : Formula t l) (sat : Satisfiable f) : Feasible f := by
  obtain ⟨v,h⟩ := sat
  obtain ⟨R,z,a,b,w,_⟩ := complete_at f v h
  exact ⟨R,z,a,b,w⟩

/-- The equivalence for the two alternating-page banks and all tests. -/
theorem stamp_reduction (f : Formula t l) : Feasible f ↔ Satisfiable f :=
  ⟨sound f, complete f⟩

end ThreeRows.Stamps
