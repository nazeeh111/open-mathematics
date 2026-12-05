import Std

namespace PuncturedVisits

/-- Sectors 1,2 and 3,4 are the original two runs. Node 5 stands for
the entire exterior interval connecting them. Each optional tail (6,7)
stands for an exterior interval ending at an endpoint of the old path. -/
structure State where
  atTwo : Bool
  atFour : Bool
  tailLeft : Bool
  tailRight : Bool

def left (s : State) := if s.atTwo then 2 else 1
def right (s : State) := if s.atFour then 4 else 3
def nodes (s : State) : List Nat := [0,1,2,3,4,5] ++
  (if s.tailLeft then [6] else []) ++ (if s.tailRight then [7] else [])

def joins (a b v w : Nat) := (v == a && w == b) || (v == b && w == a)
def edge (s : State) (v w : Nat) :=
  (v < 5 && w < 5 && ((v+1)%5 == w || (w+1)%5 == v)) ||
  joins (left s) 5 v w || joins 5 (right s) v w ||
  (s.tailLeft && joins 6 (3-left s) v w) || (s.tailRight && joins 7 (7-right s) v w)

def exceptional (s : State) := s.tailLeft && s.tailRight && (s.atTwo != s.atFour)

def route (adj : Nat → Nat → Bool) (finish : Nat → Bool) :
    (Nat → Bool) → List Nat → Prop
  | _, [] => False
  | accept, [c] => accept c = true ∧ finish c = true
  | accept, c::d::tail => accept c = true ∧ route adj finish (adj c) (d::tail)

def search (adj : Nat → Nat → Bool) (finish : Nat → Bool) :
    Nat → (Nat → Bool) → List Nat → Bool
  | 0, _, _ => false
  | k+1, accept, pool => pool.any fun c => accept c &&
      (if pool.length == 1 then finish c else search adj finish k (adj c) (pool.erase c))

private theorem exact_search (adj : Nat → Nat → Bool) (finish : Nat → Bool)
    (n : Nat) (pool : List Nat) (len : pool.length = n) (accept : Nat → Bool) :
    search adj finish n accept pool = true ↔ ∃ w, w.Perm pool ∧ route adj finish accept w := by
  induction n generalizing pool accept with
  | zero =>
    have e : pool = [] := List.length_eq_zero_iff.mp len
    subst pool
    simp [search,route]
  | succ k ih =>
    simp only [search,List.any_eq_true,Bool.and_eq_true]
    constructor
    · rintro ⟨c,hc,first,rest⟩
      have pp := List.perm_cons_erase hc
      have rem : (pool.erase c).length = k := by have := pp.length_eq; simp at this; omega
      by_cases single : pool.length = 1
      · have nil : pool.erase c = [] := List.length_eq_zero_iff.mp (by omega)
        exact ⟨[c],by rw [nil] at pp; exact pp.symm,first,by simpa [single] using rest⟩
      · simp [single] at rest
        obtain ⟨t,ht,hleg⟩ := (ih _ rem _).mp rest
        cases t with
        | nil => exact False.elim hleg
        | cons d tail => exact ⟨_,(ht.cons c).trans pp.symm,first,hleg⟩
    · rintro ⟨w,hw,hleg⟩
      cases w with
      | nil => exact False.elim hleg
      | cons c tail =>
        obtain ⟨hc,ht⟩ := List.cons_perm_iff_perm_erase.mp hw
        have rem : (pool.erase c).length = k := by
          have := hw.length_eq
          have := ht.length_eq
          simp at *
          omega
        cases tail with
        | nil =>
          have one : pool.length = 1 := by simpa using hw.length_eq.symm
          exact ⟨c,hc,hleg.1,by simpa [one] using hleg.2⟩
        | cons d tail =>
          have more : pool.length ≠ 1 := by have := hw.length_eq; simp at this; omega
          exact ⟨c,hc,hleg.1,by simpa [more] using ((ih _ rem _).mpr ⟨_,ht,hleg.2⟩)⟩

/-- In the positive cases we insist on keeping both old connector contacts,
so the oriented interval can be restored in full. In the two negative cases
even removing all endpoint restrictions does not produce a path. -/
private theorem table : ∀ a b c d : Bool,
    let s : State := ⟨a,b,c,d⟩
    let p := nodes s
    search (edge s) (fun v => v != 5) p.length (fun v => v != 5) p = !exceptional s ∧
    search (edge s) (fun _ => true) p.length (fun _ => true) p = !exceptional s := by
  decide +kernel

theorem repair_iff (s : State) :
    (∃ w, w.Perm (nodes s) ∧ route (edge s) (fun v => v != 5) (fun v => v != 5) w) ↔
    exceptional s = false := by
  rcases s with ⟨a,b,c,d⟩
  rw [← exact_search _ _ _ _ rfl, (table a b c d).1]
  simp

theorem unrestricted_iff (s : State) :
    (∃ w, w.Perm (nodes s) ∧ route (edge s) (fun _ => true) (fun _ => true) w) ↔
    exceptional s = false := by
  rcases s with ⟨a,b,c,d⟩
  rw [← exact_search _ _ _ _ rfl, (table a b c d).2]
  simp

#print axioms repair_iff
#print axioms unrestricted_iff
end PuncturedVisits
