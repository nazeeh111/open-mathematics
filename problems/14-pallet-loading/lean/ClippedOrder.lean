import Mathlib.Data.Nat.Basic

/-!
# Recovering weak order after clipping adjacent quotient gaps

Marks are listed in their common quotient permutation, including ties.
The two quotient sequences need not use the same numerical levels.
Residues likewise have only their weak order in common.
-/
namespace PalletLoading.ClippedOrder

def clip (d gap : ℕ) := min gap (d+1)

structure Gaps (d n : ℕ) (a b : ℕ → ℕ) : Prop where
  sortedA : ∀ i, i < n → a i ≤ a (i+1)
  sortedB : ∀ i, i < n → b i ≤ b (i+1)
  same : ∀ i, i < n → clip d (a (i+1) - a i) = clip d (b (i+1) - b i)

variable {a b r s : ℕ → ℕ} {d n i j u v : ℕ}

theorem Gaps.all_pairs (h : Gaps d n a b) (hij : i ≤ j) (hj : j ≤ n) :
    a i ≤ a j ∧ b i ≤ b j ∧ clip d (a j - a i) = clip d (b j - b i) := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases e : i = j+1
    · subst i
      simp
    obtain ⟨ha,hb,he⟩ := ih (by omega) (by omega)
    have x := h.sortedA j hj
    have y := h.sortedB j hj
    have z := h.same j hj
    refine ⟨le_trans ha x,le_trans hb y,?_⟩
    unfold clip at he z ⊢
    omega

theorem Gaps.shift_lt (h : Gaps d n a b) (hi : i ≤ n) (hj : j ≤ n)
    (hu : u ≤ d) (hv : v ≤ d) :
    a i + u < a j + v ↔ b i + u < b j + v := by
  rcases Nat.le_total i j with e | e
  · obtain ⟨x,y,z⟩ := h.all_pairs e hj
    unfold clip at z
    omega
  · obtain ⟨x,y,z⟩ := h.all_pairs e hi
    unfold clip at z
    omega

theorem Gaps.shift_eq (h : Gaps d n a b) (hi : i ≤ n) (hj : j ≤ n)
    (hu : u ≤ d) (hv : v ≤ d) :
    a i + u = a j + v ↔ b i + u = b j + v := by
  have x := h.shift_lt hi hj hu hv
  have y := h.shift_lt hj hi hv hu
  omega

/-- Coordinate order is lexicographic in quotient and residue. -/
theorem coordinate_lt {w q₁ q₂ r₁ r₂ : ℕ} (h₁ : r₁ < w) (h₂ : r₂ < w) :
    w*q₁+r₁ < w*q₂+r₂ ↔ q₁ < q₂ ∨ (q₁ = q₂ ∧ r₁ < r₂) := by
  rcases lt_trichotomy q₁ q₂ with lt | eq | gt
  · have v := Nat.mul_le_mul_left w (show q₁+1 ≤ q₂ by omega)
    rw [Nat.mul_succ] at v
    omega
  · subst q₂
    omega
  · have v := Nat.mul_le_mul_left w (show q₂+1 ≤ q₁ by omega)
    rw [Nat.mul_succ] at v
    omega

theorem coordinate_eq {w q₁ q₂ r₁ r₂ : ℕ} (h₁ : r₁ < w) (h₂ : r₂ < w) :
    w*q₁+r₁ = w*q₂+r₂ ↔ q₁ = q₂ ∧ r₁ = r₂ := by
  have x := coordinate_lt (q₁:=q₁) (q₂:=q₂) h₁ h₂
  have y := coordinate_lt (q₁:=q₂) (q₂:=q₁) h₂ h₁
  omega

structure Residues (n w w' : ℕ) (r s : ℕ → ℕ) : Prop where
  boundR : ∀ i, i ≤ n → r i < w
  boundS : ∀ i, i ≤ n → s i < w'
  order : ∀ i j, i ≤ n → j ≤ n → (r i < r j ↔ s i < s j)

def coord (w : ℕ) (a r : ℕ → ℕ) (i u : ℕ) := w*(a i+u)+r i

/-- Both offsets are allowed to range independently through d inclusive.
The step lengths on the two boards can even differ. -/
theorem endpoint_order {w w' : ℕ} (hq : Gaps d n a b) (hr : Residues n w w' r s)
    (hi : i ≤ n) (hj : j ≤ n) (hu : u ≤ d) (hv : v ≤ d) :
    (coord w a r i u < coord w a r j v ↔ coord w' b s i u < coord w' b s j v) ∧
    (coord w a r i u = coord w a r j v ↔ coord w' b s i u = coord w' b s j v) := by
  have er : r i = r j ↔ s i = s j := by
    have f := hr.order i j hi hj
    have g := hr.order j i hj hi
    omega
  unfold coord
  constructor
  · rw [coordinate_lt (hr.boundR i hi) (hr.boundR j hj),
        coordinate_lt (hr.boundS i hi) (hr.boundS j hj),
        hq.shift_lt hi hj hu hv,hq.shift_eq hi hj hu hv,hr.order i j hi hj]
  · rw [coordinate_eq (hr.boundR i hi) (hr.boundR j hj),
        coordinate_eq (hr.boundS i hi) (hr.boundS j hj),hq.shift_eq hi hj hu hv,er]

def carry (x y : ℕ) := if y < x then 1 else 0

/-- A fixed length is w*k+t with 0 ≤ t < w. The one-bit carry is
determined just by whether the right residue precedes the left. -/
theorem fixed_distance {w k t p q x y : ℕ} (hx : x < w) (hy : y < w) (ht : t < w) :
    w*p+x+(w*k+t) = w*q+y ↔
      q = p+k+carry x y ∧ x+t = y+w*carry x y := by
  constructor
  · intro eq
    by_cases h : x+t < w
    · have e : w*(p+k)+(x+t) = w*q+y := by rw [Nat.mul_add]; omega
      obtain ⟨a,b⟩ := (coordinate_eq h hy).mp e
      have c : carry x y = 0 := by simp [carry,show ¬ y < x by omega]
      rw [c,Nat.mul_zero]
      omega
    · have h' : x+t-w < w := by omega
      have e : w*(p+k+1)+(x+t-w) = w*q+y := by rw [Nat.mul_succ,Nat.mul_add]; omega
      obtain ⟨a,b⟩ := (coordinate_eq h' hy).mp e
      have c : carry x y = 1 := by simp [carry,show y < x by omega]
      rw [c,Nat.mul_one]
      omega
  · rintro ⟨e,f⟩
    rw [e,Nat.mul_add,Nat.mul_add]
    omega

theorem packet_distance {w k p q x y : ℕ} (hx : x < w) (hy : y < w) :
    w*p+x+w*k = w*q+y ↔ q = p+k ∧ x = y := by
  have e : w*p+x+w*k = w*(p+k)+x := by rw [Nat.mul_add]; omega
  rw [e,coordinate_eq hx hy,eq_comm (a:=p+k)]

#print axioms Gaps.all_pairs
#print axioms endpoint_order
#print axioms fixed_distance
#print axioms packet_distance

end PalletLoading.ClippedOrder
