import StampLinks
import Decode

/-!
The two banks and the separating stamp. Within the clause bank the
stored ranks and the pages are reflected. Each bank's adjacent blocks are
already joined by Link. The absolute order uses x on variables, R-y on
clauses, and z on the one intervening stamp.
-/

namespace ThreeRows.Stamps

def mirror (R : Nat) (e : Arrow) : Arrow := ⟨R - e.b, R - e.a, 1 - e.page⟩

variable {t l : Nat}

inductive Interior (R : Nat) (a : Rows t) (b : Rows l) : Arrow → Prop
  | var {e} : Link 2 a e → Interior R a b e
  | clause {e} : Link 3 b e → Interior R a b (mirror R e)

inductive Segment (R z : Nat) (a : Rows t) (b : Rows l) : Arrow → Prop
  | inner {e} : Interior R a b e → Segment R z a b e
  | left (i : Fin t) (last : i.val + 1 = t) : Segment R z a b ⟨z, a i 9, 1⟩
  | right (j : Fin l) (first : j.val = 0) : Segment R z a b ⟨z, R - b j 0, 0⟩

/-- A valid stamp order, allowing gaps between ranks. -/
structure Solution (f : Formula t l) (R z : Nat) (a : Rows t) (b : Rows l) : Prop where
  within : z ≤ R
  vlocal : ∀ i, Local 2 (a i)
  clocal : ∀ j, Local 3 (b j)
  av : ∀ i x, x < 10 → a i x ≤ R ∧ a i x ≠ z
  bv : ∀ j y, y < 14 → b j y ≤ R ∧ R - b j y ≠ z
  ai : ∀ i j x y, x < 10 → y < 10 → a i x = a j y → i = j ∧ x = y
  bi : ∀ i j x y, x < 14 → y < 14 → b i x = b j y → i = j ∧ x = y
  apart : ∀ i j x y, x < 10 → y < 14 → a i x ≠ R - b j y
  arrows : ∀ e, Segment R z a b e → e.a < e.b
  pages : ∀ e g, Segment R z a b e → Segment R z a b g → Compatible e g
  comparisons : Tests f R a b

def Feasible (f : Formula t l) :=
  ∃ R z a b, Solution f R z a b

theorem sound (f : Formula t l) (h : Feasible f) : Satisfiable f := by
  obtain ⟨_,_,_,_,s⟩ := h
  exact decode_tests f s.vlocal s.clocal s.comparisons

def middle (t l : Nat) := 20*t + 20*l
def top (t l : Nat) := 40*t + 40*l + 1

section
variable {a : Rows t} {b : Rows l}
         (va : Bank 2 (middle t l) a) (cb : Bank 3 (middle t l) b)

include va cb

theorem inner_bounds {e} (h : Interior (top t l) a b e) :
    0 < e.a ∧ e.a < e.b ∧ e.b < top t l := by
  cases h with
  | var h =>
    have u := va.range h
    unfold top middle at *
    omega
  | clause h =>
    have u := cb.range h
    simp only [mirror, top, middle] at *
    omega

theorem inner_ok {e g} (h : Interior (top t l) a b e) (k : Interior (top t l) a b g) :
    Compatible e g := by
  cases h with
  | var h =>
    cases k with
    | var k => exact va.compatible h k
    | clause k =>
      have x := va.range h
      have y := cb.range k
      intro hp
      simp only [mirror, top, middle] at *
      omega
  | clause h =>
    cases k with
    | var k =>
      have x := va.range k
      have y := cb.range h
      intro hp
      simp only [mirror, top, middle] at *
      omega
    | clause k =>
      have x := cb.range h
      have y := cb.range k
      have z := cb.compatible h k
      intro hp
      simp only [mirror, Compatible, top, middle] at *
      have w := z (by omega)
      omega

theorem left_ok {e} (i : Fin t) (hi : i.val+1 = t) (h : Interior (top t l) a b e) :
    Compatible ⟨0,a i 9,1⟩ e := by
  intro hp
  have last : Low i (a i 9) := va.last i
  unfold Low at last
  cases h with
  | var h =>
    have p := va.range h
    have ex := va.last_exposed h i hi hp.symm
    change _ ≤ a i 9 ∨ a i 9 ≤ _ at ex
    simp only
    omega
  | clause h =>
    have p := cb.range h
    simp only [mirror, middle, top] at *
    omega

theorem right_ok {e} (j : Fin l) (hj : j.val = 0) (h : Interior (top t l) a b e) :
    Compatible ⟨0,top t l - b j 0,0⟩ e := by
  have z := cb.first j
  have bounds := inner_bounds va cb h
  intro _
  simp only
  omega

theorem join_banks {f : Formula t l} (tests : Tests f (top t l) a b) :
    Solution f (top t l) 0 a b := by
  refine ⟨Nat.zero_le _, va.localOK, cb.localOK, ?_, ?_, va.distinct, cb.distinct,
    ?_, ?_, ?_, tests⟩
  · intro i x hx
    have := va.bounds i x hx
    simp only [top, middle] at *
    omega
  · intro j y hy
    have := cb.bounds j y hy
    simp only [top, middle] at *
    omega
  · intro i j x y hx hy
    have u := va.bounds i x hx
    have v := cb.bounds j y hy
    simp only [top, middle] at *
    omega
  · intro e he
    cases he with
    | inner h => exact (inner_bounds va cb h).2.1
    | left i _ => exact (va.last i).1 |> Nat.lt_of_le_of_lt (Nat.zero_le _)
    | right j first =>
      have := cb.first j
      simp only [top]
      omega
  · intro e g he hg
    cases he with
    | inner h =>
      cases hg with
      | inner k => exact inner_ok va cb h k
      | left i hi => exact (left_ok va cb i hi h).symm
      | right j hj => exact (right_ok va cb j hj h).symm
    | left i hi =>
      cases hg with
      | inner k => exact left_ok va cb i hi k
      | left u hu => unfold Compatible; simp only; omega
      | right j hj => simp [Compatible]
    | right j hj =>
      cases hg with
      | inner k => exact right_ok va cb j hj k
      | left i hi => simp [Compatible]
      | right u hu => unfold Compatible; simp only; omega

end
end ThreeRows.Stamps
