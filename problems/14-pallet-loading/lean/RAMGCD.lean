import RAMEuclid
import RAMOps

/-! Arithmetic macros. A gcd and a reduced inverse both execute the
bounded Euclidean program. The second Bézout coefficient is recovered
from the reduced inverse and the gcd, so it needs no oracle. -/

namespace PalletLoading.Waste.RAM

variable {i j a b : ℕ}

theorem inverse_small (x y : ℕ) : (inv x y).natAbs≤max x 1 := by
  by_cases h : x=0
  · simp [inv,h]
  have t := abs_mod (x.gcdB y) x (by omega)
  unfold inv
  omega

theorem partner_formula (a b : ℕ) :
    (inv a b * b - a.gcd b)/(a:ℤ)=partner a b := by
  rcases Nat.eq_zero_or_pos a with z|pos
  · simp [z,partner]
  have eq : inv a b * b - a.gcd b=partner a b * a := by
    unfold inv partner
    rw [Int.emod_def,Nat.gcd_eq_gcd_ab]
    ring
  rw [eq,Int.mul_ediv_cancel _ (by omega : (a:ℤ)≠0)]

namespace Reg

private theorem limit (x : N i) (y : N j) :
    (Euclid.compute x.val y.val).2.steps≤256*(i+j+1) ∧
      Fits (cap (i+j+1)) (Euclid.compute x.val y.val).2.peak := by
  have p := x.pos
  have h := Euclid.bounds (by omega : 0<i+j)
    (x.out.up (by omega : i≤i+j)) (y.out.up (by omega : j≤i+j))
  exact ⟨h.1.trans (by omega),h.2⟩

def gcd (x : N i) (y : N j) : N (i+j+1) :=
  let g := Euclid.compute x.val y.val
  (x.pair y).block g.1.1 g.2 (by
    dsimp only [g]
    rw [Euclid.value]
    change Fits (i+j+1) (x.val.gcd y.val)
    rcases Nat.eq_zero_or_pos x.val with zero|pos
    · rw [zero,Nat.gcd_zero_left]
      exact y.out.up (by omega)
    exact (x.out.down (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _))).up (by omega))
    (limit x y).1 (limit x y).2

def inverse (x : N i) (y : N j) : Z (i+j+1) :=
  let g := Euclid.compute x.val y.val
  (x.pair y).block (g.1.2.2 % (x.val:ℤ)) g.2 (by
    dsimp only [g]
    rw [Euclid.value]
    change Fits (i+j+1) (inv x.val y.val).natAbs
    have m : Fits (i+j+1) (max x.val 1) :=
      max_lt (x.out.up (by omega : i≤i+j+1)) (one_fit (by omega : 0<i+j+1))
    exact m.down (inverse_small _ _))
    (limit x y).1 (limit x y).2

def companion (x : N i) (y : N j) :=
  (((x.inverse y).mulZ y.toInt).subZ (x.gcd y).toInt).divZ x.toInt

theorem gcd_val (x : N i) (y : N j) : (x.gcd y).val=x.val.gcd y.val := by
  change (Euclid.compute x.val y.val).1.1=_
  rw [Euclid.value]

theorem inverse_val (x : N i) (y : N j) : (x.inverse y).val=inv x.val y.val := by
  change (Euclid.compute x.val y.val).1.2.2 % (x.val:ℤ)=_
  rw [Euclid.value]
  rfl

theorem companion_val (x : N i) (y : N j) : (x.companion y).val=partner x.val y.val := by
  change ((x.inverse y).val*y.val-(x.gcd y).val)/(x.val:ℤ)=_
  rw [gcd_val,inverse_val,partner_formula]

#print axioms gcd_val
#print axioms inverse_val
#print axioms companion_val
end Reg
end PalletLoading.Waste.RAM
