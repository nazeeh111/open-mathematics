import SupportChecker
import ThreeSquares

/-! Fourteen tiles of size 3 by 4 fit a 14 by 13 board. Fifteen
survive every common replacement of the two lengths, even including
any modular loss. Two independent replacements give conflicting
requirements on the number of tiles in one orientation. -/

namespace PalletLoading.Support.Fourteen
open AxisChange Lines Grids

variable {A B u v m X p : ℕ}

private theorem after (h : m ∣ X) (p : ℕ) : (X+p)%m ≤ p := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,zero_add,Nat.mod_mod]
  exact Nat.mod_le _ _

private theorem before (h : m ∣ X+p) (ne : X%m≠0) : m-X%m ≤ p := by
  have r := Nat.mod_add_mod_eq (a:=X) (b:=p) (c:=m)
  rw [Nat.mod_eq_zero_of_dvd h] at r
  have := Nat.mod_le p m
  split at r <;> omega

/-- The available slack factors as (3u-2v)(2u-v). Both factors
measure distances to multiples of either u or v. -/
private theorem small (h : 2*v≤3*u) (d : m∣u ∨ m∣v) :
    15*(u*v)+bar (2*u+2*v) (3*u+v) m ≤ (2*u+2*v)*(3*u+v) := by
  let p := 3*u-2*v
  let q := 2*u-v
  have pe : p+2*v=3*u := by omega
  have qe : q+v=2*u := by omega
  have loss : bar (2*u+2*v) (3*u+v) m ≤ p*q := by
    unfold bar
    rcases d with a|b
    · by_cases x : (2*u+2*v)%m=0
      · rw [x,zero_mul]
        omega
      by_cases y : (3*u+v)%m=0
      · rw [y,mul_zero]
        omega
      have a₁ : m ∣ (2*u+2*v)+p := by
        rw [show (2*u+2*v)+p=5*u by omega]
        exact dvd_mul_of_dvd_right a _
      have a₂ : m ∣ (3*u+v)+q := by
        rw [show (3*u+v)+q=5*u by omega]
        exact dvd_mul_of_dvd_right a _
      exact (min_le_right _ _).trans (Nat.mul_le_mul (before a₁ x) (before a₂ y))
    · rw [show 2*u+2*v=3*v+q by omega,show 3*u+v=3*v+p by omega,mul_comm p q]
      have g : m∣3*v := dvd_mul_of_dvd_right b _
      exact (min_le_left _ _).trans (Nat.mul_le_mul (after g q) (after g p))
  have e₁ := congrArg (fun t => t*q) pe
  have e₂ := congrArg (fun t => t*(3*u)) qe
  have e₃ := congrArg (fun t => t*(2*v)) qe
  dsimp only at e₁ e₂ e₃
  linarith only [loss,e₁,e₂,e₃]

private theorem large (h : 3*u≤2*v) (d : m∣u ∨ m∣v) :
    15*(u*v)+bar (2*u+2*v) (3*v) m ≤ (2*u+2*v)*(3*v) := by
  let p := 2*v-3*u
  have x : 2*u+2*v=5*u+p := by omega
  have loss : bar (2*u+2*v) (3*v) m ≤ p*(3*v) := by
    unfold bar
    apply (min_le_left _ _).trans
    rcases d with a|b
    · rw [x]
      exact Nat.mul_le_mul (after (dvd_mul_of_dvd_right a _) p) (Nat.mod_le _ _)
    · rw [Nat.mod_eq_zero_of_dvd (show m∣3*v from dvd_mul_of_dvd_right b _),mul_zero]
      exact Nat.zero_le _
  calc
    _ ≤ 15*(u*v)+p*(3*v) := add_le_add le_rfl loss
    _ = _ := by rw [x]; ring

/-- These three required fitting sums suffice for the common replacement
to allow 15 in its modular area test. -/
theorem three_sums (hm : 0<m) (d : m∣u ∨ m∣v)
    (x : 2*u+2*v≤A) (y : 3*u+v≤B) (y' : 3*v≤B) :
    15*(u*v)+bar A B m ≤ A*B := by
  rcases le_total (2*v) (3*u) with h|h
  · exact enlarge hm x y (small h d)
  · exact enlarge hm x y' (large h d)

theorem all_common (hm : 0<m) (d : m∣u ∨ m∣v)
    (x : FitsInto 14 3 4 A u v) (y : FitsInto 13 3 4 B u v) :
    15*(u*v)+bar A B m ≤ A*B :=
  three_sums hm d (x 2 2 (by decide)) (by simpa using y 3 1 (by decide))
    (by simpa using y 0 3 (by decide))

def lower : Probe := ⟨4,5,4,6,4⟩
def upper : Probe := ⟨4,7,4,6,4⟩

/-- The first probe requires at least ten of the 4 by 3 orientation.
The second allows at most eight. Each test alone has a nonempty interval. -/
theorem conflict : lower.span 14 13 3 4 15 = (10,15) ∧
    upper.span 14 13 3 4 15 = (0,8) ∧ verify 14 13 3 4 15 lower upper = true := by
  decide

theorem exact_count (n : ℕ) : RealPacks 14 13 3 4 n ↔ n≤14 := by
  constructor
  · intro h
    by_contra big
    exact verify_sound conflict.2.2 (Samples.restrict h (by omega))
  · intro h
    have left : Cert 8 13 3 4 1 (8*12) :=
      one ⟨0,0,8,12⟩ (Or.inr ⟨by decide,by decide⟩) ⟨by decide,by decide⟩
    have right : Cert 6 13 3 4 1 (6*12) :=
      one ⟨0,0,6,12⟩ (Or.inl ⟨by decide,by decide⟩) ⟨by decide,by decide⟩
    exact Samples.restrict ((left.next right).sound (n:=14) (by decide) (by decide)) h

#print axioms three_sums
#print axioms all_common
#print axioms conflict
#print axioms exact_count
end PalletLoading.Support.Fourteen
