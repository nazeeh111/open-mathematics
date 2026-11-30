import Std

namespace Lattice

abbrev Rows := Nat → Int × Int

def one : Rows := fun j => if j = 0 then (1, 0) else (0, 0)

/-- Integer-coefficient reconstruction (U-qV, z(qU+V)).
The first output coefficient is undelayed, and the second has zero at 0. -/
def gate (q : Int) (p : Rows) : Rows := fun j =>
  ((p j).1 - q * (p j).2,
   match j with
   | 0 => 0
   | i+1 => q * (p i).1 + (p i).2)

/-- Outermost stage first, as in the order in which parameters are peeled. -/
def run : List Int → Rows
  | [] => one
  | q :: qs => gate q (run qs)

def bounded (p : Rows) := ∀ j, -1 ≤ (p j).1 ∧ (p j).1 ≤ 1 ∧
    -1 ≤ (p j).2 ∧ (p j).2 ≤ 1

theorem initial (qs : List Int) : run qs 0 = (1, 0) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [run, gate, ih]

private theorem read_parameter (q : Int) (qs : List Int) :
    (run (q :: qs) 1).2 = q := by simp [run, gate, initial]

private theorem peel (q : Int) (p : Rows) (hq : q = -1 ∨ q = 0 ∨ q = 1)
    (hb : bounded (gate q p)) : bounded p := by
  intro i
  obtain ⟨la,ua,_,_⟩ := hb i
  obtain ⟨_,_,lb,ub⟩ := hb (i+1)
  change -1 ≤ (p i).1 - q * (p i).2 at la
  change (p i).1 - q * (p i).2 ≤ 1 at ua
  change -1 ≤ q * (p i).1 + (p i).2 at lb
  change q * (p i).1 + (p i).2 ≤ 1 at ub
  rcases hq with rfl | rfl | rfl <;> simp at la ua lb ub <;> omega

/-- A bound on the final coefficients constrains every intermediate stage. -/
theorem integral_parameters (qs : List Int) (hb : bounded (run qs)) :
    ∀ q ∈ qs, q = -1 ∨ q = 0 ∨ q = 1 := by
  induction qs with
  | nil => simp
  | cons d ds ih =>
    have h := hb 1
    rw [read_parameter] at h
    have hd : d = -1 ∨ d = 0 ∨ d = 1 := by omega
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact hd
    · exact ih (peel d (run ds) hd hb) q ht

def normProduct : List Int → Int
  | [] => 1
  | q :: qs => (1 + q*q) * normProduct qs

theorem power_of_two (qs : List Int) (hb : bounded (run qs)) :
    ∃ k : Nat, normProduct qs = 2^k := by
  induction qs with
  | nil => exact ⟨0, rfl⟩
  | cons q qs ih =>
    have hq := integral_parameters (q::qs) hb q (List.mem_cons_self ..)
    obtain ⟨k,hk⟩ := ih (peel q (run qs) hq hb)
    rcases hq with rfl | rfl | rfl
    · exact ⟨k+1, by simp [normProduct, hk, Int.pow_succ, Int.mul_comm]⟩
    · exact ⟨k, by simp [normProduct, hk]⟩
    · exact ⟨k+1, by simp [normProduct, hk, Int.pow_succ, Int.mul_comm]⟩

/-- Flatten both coefficient rows into a single list. Each entry stores
the two contributions (F_j,(G/d)_j) before multiplying the second by u. -/
def occupied (u : Int) : List (Int × Int) → Nat
  | [] => 0
  | (f,g) :: xs => (if f + u*g = 0 then 0 else 1) + occupied u xs

def squareEnergy : List (Int × Int) → Nat
  | [] => 0
  | (f,g) :: xs => f.natAbs*f.natAbs + g.natAbs*g.natAbs + squareEnergy xs

private theorem has_energy (x : Int) (h : x ≠ 0) : 1 ≤ x.natAbs*x.natAbs := by
  have hp : 1 ≤ x.natAbs := by omega
  exact Nat.mul_le_mul hp hp

theorem occupied_le_energy (u : Int) (xs : List (Int × Int)) :
    occupied u xs ≤ squareEnergy xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih =>
    rcases p with ⟨f,g⟩
    simp only [occupied,squareEnergy]
    split
    · omega
    · by_cases hf : f = 0
      · have hg : g ≠ 0 := by intro eq; subst g; simp_all
        have := has_energy g hg
        omega
      · have := has_energy f hf
        omega

/-- For a nonzero numerator u, the support at the required output length
and the two branch energies imply |u|=1. The rational lattice argument
supplies the occupancy and energy identities and uses t=2^a. -/
theorem numerator_unit (xs : List (Int × Int)) (u : Int) (hu : u ≠ 0)
    (t d : Nat) (ht : 0 < t)
    (hcount : occupied u xs = t*(d*d+u.natAbs*u.natAbs))
    (henergy : squareEnergy xs = t*(d*d+1)) : u = -1 ∨ u = 1 := by
  have le := occupied_le_energy u xs
  rw [hcount,henergy] at le
  by_cases h : 2 ≤ u.natAbs
  · have hh := Nat.mul_le_mul h h
    have lt : t*(d*d+1) < t*(d*d+u.natAbs*u.natAbs) :=
      Nat.mul_lt_mul_of_pos_left (by omega) ht
    omega
  · omega

#print axioms numerator_unit
#print axioms integral_parameters
#print axioms power_of_two

end Lattice
