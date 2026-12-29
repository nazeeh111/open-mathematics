import PCBasis

/-!
The lower central series of the ordinary group. The predicates below
use a zero-based index: Lower 0 is the entire group, and Lower r is
the usual gamma_(r+1). A factor of binary dimension d is exhibited by
a complete, irredundant list of 2^d cosets of a subgroup containing
all squares and commutators of the previous term.
-/

namespace UniversalInvolutionGroup.PC

open ColourDescent
local infixr:70 " * " => U.mul

def Lower : Nat → G4 → Prop
  | 0, _ => True
  | r+1, x => ∀ S : G4 → Prop, U.Closed S →
      (∀ y, Lower r y → ∀ z, S (U.comm y z)) → S x

def BinaryFactor (r d : Nat) : Prop :=
  (∀ x, Lower r x → Lower (r+1) (square U.mul x)) ∧
  (∀ x y, Lower r x → Lower r y → Lower (r+1) (U.comm x y)) ∧
  ∃ f : Fin (2^d) → G4, (∀ i, Lower r (f i)) ∧
    (∀ x, Lower r x → ∃ i, Lower (r+1) (U.inv (f i) * x)) ∧
    (∀ i j, Lower (r+1) (U.inv (f i) * f j) → i = j)

def ClassTen : Prop := (∀ x, Lower 10 x → x = U.one) ∧ ∃ x, Lower 9 x ∧ x ≠ U.one

def Factors : Prop :=
  BinaryFactor 0 4 ∧ BinaryFactor 1 6 ∧ BinaryFactor 2 8 ∧ BinaryFactor 3 18 ∧
  BinaryFactor 4 24 ∧ BinaryFactor 5 44 ∧ BinaryFactor 6 60 ∧ BinaryFactor 7 60 ∧
  BinaryFactor 8 32 ∧ BinaryFactor 9 12

theorem lower_closed (r : Nat) : U.Closed (Lower r) := by
  cases r with
  | zero => exact ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩
  | succ r =>
    constructor
    · exact fun _ h _ => h.one
    · intro x y hx hy S h c
      exact h.mul (hx S h c) (hy S h c)
    · intro x hx S h c
      exact h.inv (hx S h c)

theorem lower_comm {r : Nat} {x : G4} (h : Lower r x) (y : G4) :
    Lower (r+1) (U.comm x y) :=
  fun _ _ c => c x h y

theorem lower_step (r : Nat) {x : G4} (h : Lower (r+1) x) : Lower r x := by
  induction r generalizing x with
  | zero => trivial
  | succ r ih =>
    exact h _ (lower_closed (r+1)) (fun _ hy z => lower_comm (ih hy) z)

theorem lower_normal {r : Nat} {x : G4} (h : Lower (r+1) x) (y : G4) :
    Lower (r+1) (U.conj x y) := by
  rw [U.comm_conj_right]
  exact (lower_closed _).mul h (lower_comm (lower_step r h) y)

theorem parent_right_mark : ∀ k : Ix, (right k).val < 4 := by
  set_option maxRecDepth 20000 in
    decide +kernel

theorem basis_lower (r : Nat) (k : Ix) (h : r+1 ≤ table.weight k) :
    Lower r (basis k) := by
  induction r generalizing k with
  | zero => trivial
  | succ r ih =>
    have b : 4 ≤ k.val := by
      by_cases lt : k.val < 4
      · have := (table_bounds k).2.2.mpr lt; omega
      · omega
    have w := (parents k b).2.2.2.2.1
    have one := (table_bounds (right k)).2.2.mpr (parent_right_mark _)
    rw [basis_bracket k b]
    exact lower_comm (ih _ (by omega)) _

def letters (r : Nat) : List G4 :=
  ((List.finRange 268).drop (start (r+1))).map basis

theorem letters_iff {r : Nat} (hr : r ≤ 10) (x : G4) :
    x ∈ letters r ↔ ∃ i : Ix, r+1 ≤ table.weight i ∧ basis i = x := by
  unfold letters
  rw [List.mem_map]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨i,(table_cut i (by omega : r+1 ≤ 20)).mp (in_suffix.mp hi),e⟩
  · rintro ⟨i,hi,e⟩
    exact ⟨i,in_suffix.mpr ((table_cut i (by omega : r+1 ≤ 20)).mpr hi),e⟩

theorem letters_sq (r : Nat) (x : G4) (h : x ∈ letters r) : square U.mul x = U.one := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact basis_sq i

theorem words_closed (r : Nat) : U.Closed (U.Positive (letters r)) :=
  ⟨.one,U.positive_mul,U.positive_inv (letters_sq _)⟩

theorem words_lower {r : Nat} (hr : r ≤ 10) {x : G4} (h : U.Positive (letters r) x) :
    Lower r x := by
  induction h with
  | one => exact (lower_closed r).one
  | snoc _ hy ih =>
    obtain ⟨i,hi,rfl⟩ := (letters_iff hr _).mp hy
    exact (lower_closed r).mul ih (basis_lower r i hi)

def Presented : Prop := ∀ j i : Ix, i < j →
  U.comm (basis j) (basis i) = repr U basis (table.tail j i)

variable (rel : Presented)
include rel

theorem letter_comm {r t : Nat} (hr : r ≤ 10) (ht : t ≤ 10)
    (x y : G4) (hx : x ∈ letters r) (hy : y ∈ letters t)
    {u : Nat} (hu : u ≤ 10) (le : u ≤ r+t+1) :
    U.Positive (letters u) (U.comm x y) := by
  obtain ⟨i,hi,rfl⟩ := (letters_iff hr x).mp hx
  obtain ⟨j,hj,rfl⟩ := (letters_iff ht y).mp hy
  have side (a b : Ix) (lt : b < a) (w : u+1 ≤ table.weight a + table.weight b) :
      U.Positive (letters u) (U.comm (basis a) (basis b)) := by
    rw [rel _ _ lt]
    apply positive_eval
    intro k hk
    exact (table_cut k (by omega : u+1 ≤ 20)).mpr
      (Nat.le_trans w (table_graded a b lt k hk).2)
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|lt
  · rw [M.sq_symm (basis_sq _) (basis_sq _)]
    exact side j i lt (by omega)
  · rw [Fin.ext eq,U.comm_eq_one_iff.mpr (show U.Commutes (basis j) (basis j) from rfl)]
    exact .one
  · exact side i j lt (by omega)

theorem comm_mark {r : Nat} (hr : r < 10) {x : G4} (hx : U.Positive (letters r) x)
    (i : Fin 4) : U.Positive (letters (r+1)) (U.comm x (gen i)) := by
  have h (y : G4) (hy : y ∈ letters r) :
      U.Positive (letters (r+1)) (U.comm y (gen i)) := by
    have b : gen i ∈ letters 0 := List.mem_map.mpr
      ⟨marks i,in_suffix.mpr (show 0 ≤ (marks i).val from Nat.zero_le _),mark_basis i⟩
    exact letter_comm rel (by omega : r ≤ 10) (by decide) y (gen i) hy b hr (by omega)
  induction hx with
  | one => rw [U.comm_one_left]; exact .one
  | snoc _ hy ih =>
    rw [U.comm_mul_left]
    apply U.positive_mul _ (h _ hy)
    exact U.positive_conj (S := letters r) (T := letters (r+1))
      (fun t ht u hu => letter_comm rel hr (by omega) t u ht hu hr (by omega)) ih hy

theorem comm_word {r : Nat} (hr : r < 10) {x : G4} (hx : U.Positive (letters r) x)
    (y : G4) : U.Positive (letters (r+1)) (U.comm x y) := by
  refine induction_on_marks (fun z => U.Positive (letters (r+1)) (U.comm x z)) ?_ ?_ y
  · change U.Positive _ (U.comm x U.one)
    rw [U.comm_one_right]; exact .one
  · intro z i ih
    change U.Positive _ (U.comm x (U.mul z (gen i)))
    rw [U.comm_mul_right]
    have b : gen i ∈ letters 0 := List.mem_map.mpr
      ⟨marks i,in_suffix.mpr (show 0 ≤ (marks i).val from Nat.zero_le _),mark_basis i⟩
    exact U.positive_mul (comm_mark rel hr hx i)
      (U.positive_conj (T := letters (r+1)) (S := letters 0)
        (fun t ht u hu => letter_comm rel hr (by decide) t u ht hu hr (by omega)) ih b)

theorem lower_words {r : Nat} (hr : r ≤ 10) {x : G4} (hx : Lower r x) :
    U.Positive (letters r) x := by
  induction r generalizing x with
  | zero =>
    rw [letters,show start (0+1) = 0 from rfl,List.drop_zero]
    exact basis_generates x
  | succ r ih =>
    exact hx _ (words_closed _) (fun y hy z => comm_word rel hr (ih (by omega) hy) z)

theorem lower_square {r : Nat} (hr : r < 10) {x : G4} (hx : Lower r x) :
    Lower (r+1) (square U.mul x) := by
  have h := lower_words rel (by omega : r ≤ 10) hx
  refine words_lower hr (U.square_tail (letters_sq r) (letters_sq (r+1)) ?_ ?_ h)
  · intro t ht u hu
    exact letter_comm rel hr (by omega) t u ht hu hr (by omega)
  · intro t ht u hu
    exact letter_comm rel (by omega) (by omega) t u ht hu hr (by omega)

theorem lower_zero {x : G4} (hx : Lower 10 x) : x = U.one := by
  have h := lower_words rel (Nat.le_refl 10) hx
  change U.Positive (((List.finRange 268).drop 268).map basis) x at h
  rw [List.drop_eq_nil_of_le (by rw [List.length_finRange]; exact Nat.le_refl _),List.map_nil] at h
  induction h with
  | one => rfl
  | snoc _ hs _ => cases hs

theorem height_ten (x : G4) : U.UpperTerm 10 x := by
  have aux (k r : Nat) (h : r+k = 10) (z : G4) (hz : Lower r z) : U.UpperTerm k z := by
    induction k generalizing r z with
    | zero =>
      have e : r = 10 := by omega
      subst r
      exact lower_zero rel hz
    | succ k ih => exact fun y => ih (r+1) (by omega) _ (lower_comm hz y)
  exact aux 10 0 rfl x trivial

end UniversalInvolutionGroup.PC
