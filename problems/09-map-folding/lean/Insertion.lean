import StampCombine

/-! The internal strip in the minimality reduction. Three separating
stamps occupy odd ranks. The two banks occupy even ranks. The clause
bank is traversed from the far end, leaving the last rank available
as the outgoing terminal. -/
namespace ThreeRows.Stamps.Insertion

variable {t l : Nat} {a : Rows t} {b : Rows l}

def z₁ (t : Nat) := 40*t + 1
def z₂ (t l : Nat) := 2*middle t l + 1
def z₃ (t l : Nat) := 2*(middle t l + 20*t) + 1

def magnify (e : Arrow) : Arrow := ⟨2*e.a,2*e.b,e.page⟩

inductive Extra (a : Rows t) (b : Rows l) : Arrow → Prop
  | left (i : Fin t) (last : i.val+1 = t) : Extra a b ⟨2*a i 9,z₁ t,1⟩
  | one : Extra a b ⟨z₁ t,z₂ t l,0⟩
  | two : Extra a b ⟨z₂ t l,z₃ t l,1⟩
  | right (j : Fin l) (last : j.val+1 = l) :
    Extra a b ⟨z₃ t l,2*(top t l - b j 13),0⟩

inductive Edge (a : Rows t) (b : Rows l) : Arrow → Prop
  | bank {e} (h : Interior (top t l) a b e) : Edge a b (magnify e)
  | join {e} (h : Extra a b e) : Edge a b e

/-- Ranks of the variables are 2*a and those of the clauses
are 2*(top-b). The first and last ranks are the free terminals. -/
structure Plan (f : Formula t l) (a : Rows t) (b : Rows l) : Prop where
  vars : ∀ i, Local 2 (a i)
  clauses : ∀ j, Local 3 (b j)
  tests : Tests f (top t l) a b
  vars_inj : ∀ i j x y, x < 10 → y < 10 → a i x = a j y → i = j ∧ x = y
  clauses_inj : ∀ i j x y, x < 14 → y < 14 → b i x = b j y → i = j ∧ x = y
  apart : ∀ i j x y, x < 10 → y < 14 → a i x ≠ top t l - b j y
  vb : ∀ i x, x < 10 → 0 < a i x ∧ a i x < top t l
  cb : ∀ j y, y < 14 → 0 < b j y ∧ b j y < top t l
  left : ∀ i : Fin t, i.val = 0 → a i 0 = 1
  right : ∀ j : Fin l, j.val = 0 → b j 0 = 1
  steps : 2 < z₁ t ∧ z₁ t < z₂ t l ∧ z₂ t l < z₃ t l ∧ z₃ t l < 2*(top t l-1)
  forward : ∀ e, Edge a b e → e.a < e.b
  clear : ∀ e g, Edge a b e → Edge a b g → Compatible e g

set_option maxHeartbeats 4000000

section
variable (va : Bank 2 (middle t l) a) (cb : Bank 3 (middle t l) b)

include va cb

private theorem compat {e g} (h : Extra a b e) (k : Interior (top t l) a b g) :
    Compatible e (magnify g) := by
  cases h with
  | left i hi =>
    have z : Low i (a i 9) := va.last i
    unfold Low at z
    intro hp
    cases k with
    | var v =>
      have y := va.range v
      have ex := va.last_exposed v i hi hp.symm
      change _ ≤ a i 9 ∨ a i 9 ≤ _ at ex
      simp only [magnify, z₁, middle] at *
      omega
    | clause v =>
      have y := cb.range v
      simp only [magnify, mirror, z₁, top, middle] at *
      omega
  | one =>
    intro hp
    cases k with
    | var v =>
      have y := va.range v
      simp only [magnify, z₁, z₂, middle] at *
      omega
    | clause v =>
      have y := cb.range v
      simp only [magnify, mirror, z₁, z₂, top, middle] at *
      omega
  | two =>
    intro hp
    cases k with
    | var v =>
      have y := va.range v
      simp only [magnify, z₂, z₃, middle] at *
      omega
    | clause v =>
      have y := cb.range v
      simp only [magnify, mirror, z₂, z₃, top, middle] at *
      omega
  | right j hj =>
    have z : Low j (b j 13) := cb.last j
    unfold Low at z
    intro hp
    cases k with
    | var v =>
      have y := va.range v
      simp only [magnify, z₃, top, middle] at *
      omega
    | clause v =>
      have y := cb.range v
      simp only [magnify, mirror] at hp
      have ex := cb.last_exposed v j hj (by omega)
      change _ ≤ b j 13 ∨ b j 13 ≤ _ at ex
      simp only [magnify, mirror, z₃, top, middle] at *
      omega

theorem insert_banks (ht : 0 < t) (hl : 0 < l) {f : Formula t l}
    (tests : Tests f (top t l) a b) : Plan f a b := by
  have z := join_banks va cb tests
  have steps : 2 < z₁ t ∧ z₁ t < z₂ t l ∧ z₂ t l < z₃ t l ∧ z₃ t l < 2*(top t l-1) := by
    unfold z₁ z₂ z₃ top middle
    omega
  refine ⟨va.localOK,cb.localOK,tests,z.ai,z.bi,z.apart,?_,?_,?_,?_,steps,?_,?_⟩
  · intro i x h
    have := va.bounds i x h
    simp only [top, middle] at *
    omega
  · intro j x h
    have := cb.bounds j x h
    simp only [top, middle] at *
    omega
  · intro i hi
    simp [va.first,hi]
  · intro i hi
    simp [cb.first,hi]
  · intro e h
    cases h with
    | bank h =>
      have := inner_bounds va cb h
      simp only [magnify]
      omega
    | join h =>
      cases h with
      | left i hi =>
        have y : Low i (a i 9) := va.last i
        simp only [Low,z₁] at *
        omega
      | one => exact steps.2.1
      | two => exact steps.2.2.1
      | right j hj =>
        have y : Low j (b j 13) := cb.last j
        simp only [Low,z₃,top,middle] at *
        omega
  · intro e g h k
    cases h with
    | bank h =>
      cases k with
      | bank k =>
        intro hp
        have x := inner_ok va cb h k hp
        simp only [magnify]
        omega
      | join k => exact (compat va cb k h).symm
    | join h =>
      cases k with
      | bank k => exact compat va cb h k
      | join k =>
        cases h <;> cases k <;> simp [Compatible] <;> omega

end

theorem equivalence (f : Formula t l) (ht : 0 < t) (hl : 0 < l) :
    Satisfiable f ↔ ∃ a b, Plan f a b := by
  constructor
  · rintro ⟨v,ok⟩
    let pick (j : Fin l) := Classical.choose (ok j)
    have hit (j : Fin l) : v (f.name j (pick j)) = f.positive j (pick j) :=
      Classical.choose_spec (ok j)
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
    refine ⟨a,b,insert_banks va cb ht hl ⟨?_,?_⟩⟩
    · intro i j
      have x : u i 7 = 7 := by dsimp [u]; cases v i <;> decide
      have y : w j 11 = 11 := by dsimp [w]; generalize pick j = k; revert k; decide +kernel
      simp [a,b,pack,x,y,top,middle,count] <;> omega
    · intro j i
      by_cases e : i = pick j
      · subst i
        have x : u (f.name j (pick j)) (mark (f.positive j (pick j))) < 6 := by
          rw [← hit j]
          dsimp [u]
          cases v (f.name j (pick j)) <;> decide
        have y := cb.bounds j (signal (pick j).val) (by unfold signal count; omega)
        unfold a pack
        rw [if_pos (show _ < count 2 - 4 from x)]
        simp only [top,middle] at *
        omega
      · have low : ∀ p i : Fin 3, i ≠ p → crank p (signal i.val) < 10 := by decide +kernel
        have y : w j (signal i.val) < 10 := low (pick j) i e
        have x := va.bounds (f.name j i) (mark (f.positive j i)) (by unfold mark count; split <;> decide)
        unfold b pack
        rw [if_pos (show w j (signal i.val) < count 3 - 4 from y)]
        simp only [top,middle] at *
        omega
  · rintro ⟨a,b,s⟩
    exact decode_tests f s.vars s.clauses s.tests

end ThreeRows.Stamps.Insertion
