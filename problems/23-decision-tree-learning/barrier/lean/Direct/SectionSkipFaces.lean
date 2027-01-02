import Direct.SectionSkip

/-!
# Listing partial batch faces

List all three possibilities for every position of an offered batch.
A position can be left free, answered zero or answered one. Allowing
a new stage even after a partial batch gives a convenient upper bound
and includes every intermediate face of every admitted ordinary tree.
-/

open Finset UniformBarrier
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Pivot

variable {I : Type} {b q m : ℕ} {menu : Face I → List (Finset I)} {F : Face I}

theorem flatMap_bound {α β : Type} {f : α → List β} {L : List α} {k : ℕ}
    (cap : ∀ a ∈ L, (f a).length ≤ k) : (L.flatMap f).length ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun x hx => cap x (List.mem_cons_of_mem _ hx))
      (cap a List.mem_cons_self)

section
variable [DecidableEq I]

def partials : List I → Face I → List (Face I)
  | [], F => [F]
  | i :: is, F =>
    partials is F ++ partials is (pin F i false) ++ partials is (pin F i true)

theorem partials_length (is : List I) (F : Face I) :
    (partials is F).length = 3^is.length := by
  induction is generalizing F with
  | nil => rfl
  | cons i is ih =>
    rw [partials, List.length_append, List.length_append, List.length_cons, pow_succ,
      ih, ih, ih]
    omega

theorem mem_partials (F : Face I) (w : Input I) {is : List I} {A : Finset I}
    (sub : ∀ i ∈ A, i ∈ is) : assign F A w ∈ partials is F := by
  induction is generalizing F A with
  | nil =>
    have empty : A = ∅ := eq_empty_iff_forall_not_mem.mpr fun i hi => by
      simpa using sub i hi
    simp [partials, empty, assign_empty]
  | cons i is ih =>
    rw [partials, List.mem_append, List.mem_append]
    by_cases h : i ∈ A
    · have rec := ih (pin F i (w i)) (A := A.erase i) (by
        intro j hj
        obtain ⟨ne, mem⟩ := mem_erase.mp hj
        exact (List.mem_cons.mp (sub j mem)).resolve_left ne)
      have self : endpoint i (w i) w = w := by
        funext j
        by_cases e : j = i <;> simp [endpoint, e]
      rw [assign_pin (not_mem_erase _ _), insert_erase h, self] at rec
      cases a : w i
      · rw [a] at rec
        exact Or.inl (Or.inr rec)
      · rw [a] at rec
        exact Or.inr rec
    apply Or.inl
    apply Or.inl
    apply ih
    intro j hj
    exact (List.mem_cons.mp (sub j hj)).resolve_left (by rintro rfl; exact h hj)

end

variable [LinearOrder I]

/-- Finite menu form of the admission condition. -/
def offered (menu : Face I → List (Finset I)) (F : Face I) (S : Finset I) : Prop :=
  S ∈ menu F

def table (menu : Face I → List (Finset I)) : ℕ → Face I → List (Face I)
  | 0, F => [F]
  | q+1, F => F :: (menu F).flatMap fun S =>
    (partials (S.sort (· ≤ ·)) F).flatMap (table menu q)

theorem table_self (menu : Face I → List (Finset I)) (q : ℕ) (F : Face I) :
    F ∈ table menu q F := by
  cases q <;> exact List.mem_cons_self

theorem table_child {A S : Finset I} (mem : S ∈ menu F) (sub : A ⊆ S) (x : Input I) :
    ∀ H ∈ table menu q (assign F A x), H ∈ table menu (q+1) F := by
  intro H h
  apply List.mem_cons_of_mem
  refine List.mem_flatMap.mpr ⟨S, mem, List.mem_flatMap.mpr ⟨_, ?_, h⟩⟩
  exact mem_partials F x (fun i hi => (mem_sort (· ≤ ·)).mpr (sub hi))

theorem table_length (lists : ∀ A, (menu A).length ≤ m)
    (width : ∀ A, ∀ S ∈ menu A, S.card ≤ b) (q : ℕ) (F : Face I) :
    (table menu q F).length ≤ (m * 3^b + 1)^q := by
  induction q generalizing F with
  | zero => exact le_rfl
  | succ q ih =>
    let M := m * 3^b + 1
    have step (S : Finset I) (mem : S ∈ menu F) :
        ((partials (S.sort (· ≤ ·)) F).flatMap (table menu q)).length ≤ 3^b * M^q := by
      refine (flatMap_bound fun A _ => ih A).trans ?_
      rw [partials_length, length_sort]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (width F S mem))
    have pos : 1 ≤ M^q := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [table, List.length_cons, pow_succ', Nat.add_mul, one_mul, Nat.mul_assoc]
    exact Nat.add_le_add ((flatMap_bound step).trans (Nat.mul_le_mul_right _ (lists F))) pos

end Direct.Section.Skip
