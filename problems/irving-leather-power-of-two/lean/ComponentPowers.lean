import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-! Arithmetic of the component-size exclusion, conditional on the numerical
component caps. Finite tables are certified by all necessary Bellman inequalities. -/
namespace IrvingLeather.ComponentPowers

def a : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k+2 => 3 * a (k+1) ^ 2 - 2 * a k ^ 4

def cap (j : ℕ) : ℕ :=
  ([1, 1, 2, 3, 10, 16, 48, 131, 394, 1485, 4063, 11155] : List ℕ)[j]?.getD 0

def admissible (h : ℕ) (sizes : List ℕ) := ∀ j ∈ sizes, 0 < j ∧ j ≤ h

def productBound (sizes : List ℕ) : ℕ := (sizes.map cap).prod

private def T9 (n : ℕ) : ℕ :=
  ([
    1, 1, 2, 3, 10,
    16, 48, 131, 394, 1485,
    1485, 2970, 4455, 14850, 23760,
    71280, 194535, 585090, 2205225, 2205225,
    4410450, 6615675, 22052250, 35283600, 105850800,
    288884475, 868858650, 3274759125, 3274759125, 6549518250,
    9824277375, 32747591250, 52396146000, 157188438000, 428993445375,
    1290255095250, 4863017300625, 4863017300625, 9726034601250, 14589051901875,
    48630173006250, 77808276810000, 233424830430000, 637055266381875, 1916028816446250,
    7221580691428125, 7221580691428125, 14443161382856250, 21664742074284375, 72215806914281250,
    115545291062850000, 346635873188550000, 946027070577084375, 2845302792422681250, 10724047326770765625,
    10724047326770765625, 21448094653541531250, 32172141980312296875, 107240473267707656250, 171584757228332250000,
    514754271684996750000, 1404850199806970296875, 4225274646747681656250, 15925210280254586953125, 15925210280254586953125
  ] : List ℕ)[n]?.getD 0

private def T11 (n : ℕ) : ℕ :=
  ([
    1, 1, 2, 3, 10,
    16, 48, 131, 394, 1485,
    4063, 11155, 11155, 22310, 40630,
    111550, 195024
  ] : List ℕ)[n]?.getD 0

private theorem row9 : ∀ s : Fin 65, ∀ j : Fin 10, 0 < j.val → s.val+j.val ≤ 64 →
    cap j.val * T9 s.val ≤ T9 (j.val+s.val) := by decide

private theorem row11 : ∀ s : Fin 17, ∀ j : Fin 12, 0 < j.val → s.val+j.val ≤ 16 →
    cap j.val * T11 s.val ≤ T11 (j.val+s.val) := by decide

private theorem tableBound (N h : ℕ) (tab : ℕ → ℕ) (base : tab 0 = 1)
    (row : ∀ s : Fin (N+1), ∀ j : Fin (h+1), 0 < j.val → s.val+j.val ≤ N →
      cap j.val * tab s.val ≤ tab (j.val+s.val))
    (xs : List ℕ) (ok : admissible h xs) (size : xs.sum ≤ N) : productBound xs ≤ tab xs.sum := by
  induction xs with
  | nil => simp [productBound, base]
  | cons j xs ih =>
    have hj := ok j (by simp)
    have tail : admissible h xs := fun k hk => ok k (by simp [hk])
    change j + xs.sum ≤ N at size
    change cap j * productBound xs ≤ tab (j+xs.sum)
    exact (Nat.mul_le_mul_left _ (ih tail (by omega))).trans
      (row ⟨xs.sum, by omega⟩ ⟨j, by omega⟩ hj.1 (by simpa [Nat.add_comm] using size))

theorem sixteen (xs : List ℕ) (ok : admissible 11 xs) (size : xs.sum = 16) :
    productBound xs ≤ 195024 := by
  have bound := tableBound 16 11 T11 (by decide) row11 xs ok size.le
  rw [size] at bound
  exact bound

theorem sixteenStrict (xs : List ℕ) (ok : admissible 11 xs) (size : xs.sum = 16) :
    productBound xs < a 4 := (sixteen xs ok size).trans_lt (by decide)

theorem squareStep (k : ℕ) : a k ^ 2 ≤ a (k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have bound := Nat.pow_le_pow_left ih 2
    rw [← pow_mul] at bound
    change a k ^ 4 ≤ a (k+1) ^ 2 at bound
    change a (k+1) ^ 2 ≤ 3 * a (k+1) ^ 2 - 2 * a k ^ 4
    omega

private theorem aPos (k : ℕ) : 0 < a k := by
  induction k with
  | zero => decide
  | succ k ih => exact (Nat.pow_pos ih (n := 2)).trans_le (squareStep k)

private theorem initialRate : ∀ j : Fin 10, 0 < j.val → cap j.val ^ 128 < a 7 ^ j.val := by decide

private theorem rate (k : ℕ) (hk : 7 ≤ k) (j : ℕ) (hj : 0 < j ∧ j ≤ 9) :
    cap j ^ (2^k) < a k ^ j := by
  induction k, hk using Nat.le_induction with
  | base => exact initialRate ⟨j, by omega⟩ hj.1
  | succ k hk ih =>
    calc
      cap j ^ (2^(k+1)) = (cap j ^ (2^k)) ^ 2 := by rw [pow_succ 2 k, pow_mul]
      _ < (a k ^ j) ^ 2 := by
        gcongr
        decide
      _ = (a k ^ 2) ^ j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j 2]
      _ ≤ a (k+1) ^ j := Nat.pow_le_pow_left (squareStep k) j

private theorem productRate (k : ℕ) (hk : 7 ≤ k) (xs : List ℕ) (ok : admissible 9 xs) :
    productBound xs ^ (2^k) ≤ a k ^ xs.sum ∧
      (xs ≠ [] → productBound xs ^ (2^k) < a k ^ xs.sum) := by
  induction xs with
  | nil => simp [productBound]
  | cons j xs ih =>
    have tail : admissible 9 xs := fun i hi => ok i (by simp [hi])
    have h : productBound (j::xs) ^ (2^k) < a k ^ (j::xs).sum := by
      change (cap j * productBound xs) ^ (2^k) < a k ^ (j+xs.sum)
      rw [mul_pow, pow_add]
      exact (Nat.mul_le_mul_left _ (ih tail).1).trans_lt
        (Nat.mul_lt_mul_of_pos_right (rate k hk j (ok j (by simp))) (Nat.pow_pos (aPos k)))
    exact ⟨h.le, fun _ => h⟩

/-- All powers of two from order sixteen onwards. -/
theorem nineAllPowers (k : ℕ) (hk : 4 ≤ k) (xs : List ℕ) (ok : admissible 9 xs)
    (size : xs.sum = 2^k) : productBound xs < a k := by
  by_cases large : 7 ≤ k
  · have nonempty : xs ≠ [] := by
      rintro rfl
      have := Nat.pow_pos (by decide : 0 < 2) (n := k)
      simp at size
      omega
    have h := (productRate k large xs ok).2 nonempty
    rw [size] at h
    by_contra fail
    have ge : a k ≤ productBound xs := Nat.le_of_not_lt fail
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_left ge _) h
  · have small : k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases small with rfl | rfl | rfl
    all_goals
      have bound := tableBound 64 9 T9 (by decide) row9 xs ok (by rw [size]; decide)
      rw [size] at bound
      exact bound.trans_lt (by decide)

#print axioms sixteen
#print axioms sixteenStrict
#print axioms squareStep
#print axioms nineAllPowers

end IrvingLeather.ComponentPowers
