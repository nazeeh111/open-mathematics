import Depth

/-!
Equation (7) in units of one copy.  The index r is distance from
the leaves.  At an internal node r+1 each of L batches has
L * scale r copies per unit of Z.  The totals for a depth also
multiply by the number m of nodes at that depth.
-/
namespace C7.Heights
open C7.Depth
set_option maxHeartbeats 450000
set_option maxRecDepth 12000
set_option exponentiation.threshold 30000

def L : Nat := 10^40
def F : Nat := 10^80
def base : Nat := 10^500
def scale (r : Nat) := base * F^r
def main (Z m r : Nat) := m * (scale r * Z)
def window (r : Nat) := L * scale r
def spare (q child : Nat) := (4096*q)*child

theorem square : F = L * L := by decide
theorem step (r : Nat) : scale (r+1) = F * scale r := by
  simp only [scale,Nat.pow_succ]
  ac_rfl

theorem one (Z m r : Nat) : main Z m (r+1) = main Z (m*F) r := by
  unfold main
  rw [step]
  ac_rfl

theorem size_eq (Z r : Nat) : main Z F r = 10^500*Z*F^(r+1) := by
  change F*(base*F^r*Z) = base*Z*F^(r+1)
  rw [Nat.pow_succ]
  ac_rfl

def copies (Z e q : Nat) : Nat → Nat
  | 0 => scale 0 * Z
  | r+1 => scale (r+1) * Z + window r * e + L * spare q (copies Z e q r)

def upper (Z e q b r : Nat) := scale (r+1) * b + spare q (copies Z e q r)

def layers (Z e q m : Nat) : Nat → List Level
  | 0 => []
  | r+1 =>
    ⟨m * copies Z e q (r+1), m*(window r*e), m*(L*spare q (copies Z e q r))⟩ ::
      layers Z e q (m*F) r

theorem length (Z e q m r : Nat) : (layers Z e q m r).length = r := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih => simp [layers,ih]

theorem first (Z e q m r : Nat) :
    head (main Z m r) (layers Z e q m r) = m * copies Z e q r := by
  cases r with
  | zero => simp only [layers,head,main,copies]
  | succ r => rw [layers,head]

theorem fit {Z e q : Nat} (he : e ≤ Z) (hq : q ≤ 63) (m r : Nat) :
    fits (main Z m r) (layers Z e q m r) := by
  induction r generalizing m with
  | zero => trivial
  | succ r ih =>
    rw [layers, fits]
    refine ⟨?_,?_,?_,?_⟩
    · change m * copies Z e q (r+1) ≤
        m * (scale (r+1)*Z) + m*(window r*e) + m*(L*spare q (copies Z e q r))
      rw [copies, Nat.mul_add m, Nat.mul_add m]
      exact Nat.le_refl _
    · change L * (m*(window r*e)) ≤ m * (scale (r+1)*Z)
      rw [step, square, window]
      calc
        _ = m * (L * L * scale r * e) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
    · rw [one,first]
      change L * (m*(L*spare q (copies Z e q r))) ≤
        (4096*63)*(m*F*copies Z e q r)
      rw [square, spare]
      calc
        _ = (4096*q)*(m*(L*L)*copies Z e q r) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq)
    · rw [one]
      exact ih _

theorem root {Z b q : Nat} (hb : b ≤ 2*Z) (hq : q ≤ 63) (e r : Nat) :
    10^80 * (upper Z e q b r - 2*main Z F r) ≤
      4096*63*head (main Z F r) (layers Z e q F r) := by
  rw [first]
  have small : scale (r+1)*b ≤ 2*main Z F r := by
    rw [step,main]
    calc
      _ ≤ F * scale r * (2*Z) := Nat.mul_le_mul_left _ hb
      _ = _ := by ac_rfl
  have t : upper Z e q b r - 2*main Z F r ≤ spare q (copies Z e q r) := by
    unfold upper
    omega
  calc
    _ ≤ F*spare q (copies Z e q r) := Nat.mul_le_mul_left _ t
    _ = 4096*q*(F*copies Z e q r) := by unfold spare; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq)

-- Sum of the nonroot copies by depth, including the leaves.
def below (Z e q m : Nat) : Nat → Nat
  | 0 => m * copies Z e q 0
  | r+1 => m * copies Z e q (r+1) + below Z e q (m*F) r

theorem all_levels (Z e q m r : Nat) :
    below Z e q m r = sum Level.copies (layers Z e q m r) + main Z m r := by
  induction r generalizing m with
  | zero => simp [below, sum, layers, copies, main]
  | succ r ih =>
    rw [below, ih, layers, one]
    simp only [sum, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Length in units of five letters.  Actual height is r+1. -/
def units (Z e q b r : Nat) := 420*(upper Z e q b r + below Z e q F r)

theorem extent (Z e q b r : Nat) :
    5*units Z e q b r =
      2100*(upper Z e q b r + sum Level.copies (layers Z e q F r) + main Z F r) := by
  calc
    _ = (5*420)*(upper Z e q b r + below Z e q F r) := (Nat.mul_assoc ..).symm
    _ = 2100*(upper Z e q b r + (sum Level.copies (layers Z e q F r) + main Z F r)) :=
      congrArg (fun n => 2100 * (upper Z e q b r + n)) (all_levels Z e q F r)
    _ = _ := congrArg (2100 * ·) (Nat.add_assoc ..).symm

theorem positive {Z : Nat} (hz : 0 < Z) (e q b r : Nat) : 0 < units Z e q b r := by
  have f : 0 < F := by decide
  have p : 0 < main Z F r :=
    Nat.mul_pos f (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos f)) hz)
  rw [units, all_levels]
  exact Nat.mul_pos (by decide)
    (by omega)

#print axioms C7.Heights.fit
#print axioms C7.Heights.root
#print axioms C7.Heights.extent
#print axioms C7.Heights.positive
end C7.Heights
