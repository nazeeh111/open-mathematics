import Direct.PrimeMass

/-! A binary polynomial of degree at most a with a^a distinct
prime certificates of width a. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Grid

variable {a : ℕ}

abbrev Cell (a : ℕ) := Fin a × Fin a
abbrev Plan (a : ℕ) := Fin a → Fin a

def row (j : Fin a) (x : Input (Cell a)) := decide (∀ i, x (j,i) = true)

def parity : List (Fin a) → Fn (Cell a)
  | [] => fun _ => false
  | j :: T => fun x => row j x ^^ parity T x

def witness (a : ℕ) := parity (univ : Finset (Fin a)).toList
def mask (y : Plan a) := univ.image (fun j => (j,y j))
def zero (a : ℕ) : Input (Cell a) := fun _ => false
def pulse (j : Fin a) : Input (Cell a) := fun p => decide (p.1 = j)

theorem low_row (j : Fin a) : Low a (row j) := by
  let S := univ.image (fun i : Fin a => (j,i))
  apply support (S := S) (card_image_le.trans (by rw [card_univ,Fintype.card_fin]))
  intro x y eq
  have e : ∀ i, x (j,i) = y (j,i) :=
    fun i => eq _ (mem_image_of_mem _ (mem_univ i))
  simp only [row,e]

theorem low_parity (T : List (Fin a)) : Low a (parity T) := by
  induction T with
  | nil => exact constant a false
  | cons h t ih => exact low_xor (low_row h) ih

theorem empty_rows (T : List (Fin a)) (x : Input (Cell a))
    (miss : ∀ j ∈ T, ∃ i, x (j,i) = false) : parity T x = false := by
  induction T with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨i,no⟩ := miss h (by simp)
    have first : row h x = false := by
      simp only [row,decide_eq_false_iff_not]
      exact fun u => Bool.noConfusion (no.symm.trans (u i))
    simp only [parity,first,ih (fun j hj => miss j (List.mem_cons_of_mem _ hj)),Bool.false_xor]

theorem pulse_true (j : Fin a) (T : List (Fin a)) (distinct : T.Nodup) (mem : j ∈ T) :
    parity T (pulse j) = true := by
  induction T with
  | nil => simp at mem
  | cons i t ih =>
    obtain ⟨out,no⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with e|hit
    · subst i
      have h : parity t (pulse j) = false := by
        apply empty_rows
        intro k hk
        have ne : k ≠ j := by rintro rfl; contradiction
        exact ⟨j,by simp [pulse,ne]⟩
      simp [parity,h,row,pulse]
    have e : i ≠ j := by rintro rfl; contradiction
    have off : row i (pulse j) = false := by
      have : Nonempty (Fin a) := ⟨i⟩
      simp [row,pulse,e]
    simp only [parity,off,ih no hit,Bool.false_xor]

theorem member (y : Plan a) (j : Fin a) : (j,y j) ∈ mask y :=
  mem_image_of_mem _ (mem_univ j)

theorem size (y : Plan a) : (mask y).card = a := by
  have one : Function.Injective (fun j => (j,y j)) := fun _ _ e => congrArg Prod.fst e
  rw [mask,card_image_of_injective _ one,card_univ,Fintype.card_fin]

theorem steady (y : Plan a) (x : Input (Cell a)) (agree : Agrees (mask y) x (zero a)) :
    witness a x = false := empty_rows _ _ (fun j _ => ⟨y j,agree _ (member y j)⟩)

theorem minimal (y : Plan a) : Prime (witness a) (mask y) (zero a) := by
  have base := steady y (zero a) (fun _ _ => rfl)
  refine ⟨fun x eq => (steady y x eq).trans base.symm,?_⟩
  intro S sub mono t ht
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  by_contra no
  have agree : Agrees S (pulse j) (zero a) := by
    intro p hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp (sub hp)
    have ne : k ≠ j := by rintro rfl; contradiction
    simp [pulse,zero,ne]
  have yes : witness a (pulse j) = true := pulse_true j _ (nodup_toList _) (by simp)
  exact Bool.noConfusion (yes.symm.trans ((mono _ agree).trans base))

theorem distinct (a : ℕ) :
    Valid univ (mask (a := a)) (fun _ => zero a) (witness a) := by
  refine ⟨?_,fun y _ => minimal y⟩
  intro y _ v _ h _
  funext i
  have e := member y i
  rw [h] at e
  obtain ⟨j,_,same⟩ := mem_image.mp e
  have eq : j = i := congrArg Prod.fst same
  subst j
  exact (congrArg Prod.snd same).symm

theorem many (a : ℕ) :
    ∃ (f : Fn (Cell a)) (P : Plan a → Finset (Cell a)), Low a f ∧
      Valid univ P (fun _ => zero a) f ∧ (∀ y, (P y).card = a) ∧
      Fintype.card (Plan a) = a^a := by
  refine ⟨witness a,mask,low_parity _,distinct a,size,?_⟩
  simp [Plan,Fintype.card_fun]

end Direct.Primes.Grid
