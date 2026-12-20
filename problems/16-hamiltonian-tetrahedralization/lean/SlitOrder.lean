import Std

/-!
Order of visits after a slit is closed. The positions are the parallel
paths. Positions 0 and 1 meet the exterior, positions k and k+1 meet
the target cell. At a slit adjacency j is joined to j+2 for j < k.
-/

namespace SlitOrder

def atPos (n i : Nat) : Nat :=
  if 2*i < n then 2*i else 2*n-2*i-1

def index (n j : Nat) : Nat :=
  if j % 2 = 0 then j/2 else n-1-j/2

def Linked (k u v : Nat) : Prop :=
  (u < k ∧ u+2 = v) ∨ (v < k ∧ v+2 = u) ∨
  (u = k ∧ v = k+1) ∨ (u = k+1 ∧ v = k)

theorem bounded {i n : Nat} (a : i < n) : atPos n i < n := by
  unfold atPos
  split <;> omega

theorem left_inverse {i n : Nat} (a : i < n) : index n (atPos n i) = i := by
  unfold index atPos
  split <;> split <;> omega

theorem right_inverse {j n : Nat} (a : j < n) :
    index n j < n ∧ atPos n (index n j) = j := by
  unfold atPos index
  split <;> split <;> omega

theorem join {i k : Nat} (a : i+1 < k+2) :
    Linked k (atPos (k+2) i) (atPos (k+2) (i+1)) := by
  unfold atPos Linked
  split <;> split <;> omega

def order (k : Nat) (i : Fin (k+2)) : Fin (k+2) :=
  ⟨atPos (k+2) i.val, bounded i.isLt⟩

theorem Hamiltonian (k : Nat) :
    (∀ x y, order k x = order k y → x = y) ∧
    (∀ j, ∃ i, order k i = j) ∧
    (order k ⟨0, by omega⟩).val = 0 ∧
    (order k ⟨k+1, by omega⟩).val = 1 ∧
    (∀ i (a : i+1 < k+2),
      Linked k (order k ⟨i, by omega⟩).val (order k ⟨i+1, a⟩).val) := by
  refine ⟨?_,?_,?_,?_,fun _ h => join h⟩
  · intro x y h
    apply Fin.ext
    have e : atPos (k+2) x.val = atPos (k+2) y.val :=
      congrArg Fin.val h
    rw [← left_inverse x.isLt, e, left_inverse y.isLt]
  · intro j
    exact ⟨⟨index _ j.val, (right_inverse j.isLt).1⟩,
      Fin.ext (right_inverse j.isLt).2⟩
  · simp [order, atPos]
  · simp only [order, atPos]
    split <;> omega

/-!
Group assignment along a strip. A true bit at a level means its two
marked triangles occur at different sites. The first argument of
Assign is the availability of the group before this level. The group
after it belongs either here or at the next level. The terminal group
must belong to the last level. Only the bottom level can be exceptional.
-/

def regular (delay before after : Bool) : Bool :=
  if delay then before == after else before != after

inductive Assign : Bool → List Bool → Prop where
  | stop : Assign false []
  | more {a b d : Bool} {t : List Bool} :
      regular d a b = true → Assign (!b) t → Assign a (d::t)

def parity : List Bool → Bool
  | [] => false
  | h::t => h != parity t

theorem criterion (a : Bool) (t : List Bool) :
    Assign a t ↔ a = parity t := by
  induction t generalizing a with
  | nil =>
    constructor
    · intro q
      cases q
      rfl
    · intro h
      rw [h]
      exact .stop
  | cons d t ih =>
    constructor
    · intro q
      cases q with
      | @more _ b _ _ e p =>
        have h := (ih _).mp p
        simp only [parity]
        cases a <;> cases b <;> cases d <;> simp_all [regular]
    · intro h
      refine Assign.more (b := !parity t) ?_ ((ih _).mpr (by simp))
      rw [h]
      simp only [parity]
      cases d <;> cases parity t <;> decide

theorem bottom (d : Bool) (t : List Bool) :
    ∃ b, Assign (!b) t ∧
       (regular d true b = parity (d::t)) ∧
       (regular d true b = false → (d = true ∧ b = false) ∨ (d = false ∧ b = true)) := by
  refine ⟨!parity t, (criterion _ _).mpr (by simp), ?_⟩
  simp only [parity]
  cases d <;> cases parity t <;> decide

#print axioms bounded
#print axioms left_inverse
#print axioms right_inverse
#print axioms join
#print axioms Hamiltonian
#print axioms criterion
#print axioms bottom
end SlitOrder
