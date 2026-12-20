import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/- Application check for Dai, Fan and Lin, arXiv:2612.18277v1, Theorem 1.1.
   Their asymptotic upper bound is an explicit hypothesis of crossover. -/
namespace TriangleBooks

abbrev Vertices (m : ℕ) := Fin 3 ⊕ Fin m

/-- False is red, true is blue. All vertices are distinct. Page-page edges are free. -/
def Book {V : Type} (col : V → V → Bool) (b : Bool) (m : ℕ) : Prop :=
  ∃ f : Vertices m ↪ V,
    (∀ i j : Fin 3, i ≠ j → col (f (.inl i)) (f (.inl j)) = b) ∧
    (∀ (i : Fin 3) (j : Fin m), col (f (.inl i)) (f (.inr j)) = b)

/-- The diagonal of col is never queried. -/
def Forces (N m n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V = N →
    ∀ col : V → V → Bool, (∀ x y, col x y = col y x) →
      Book col false m ∨ Book col true n

/-- The defining threshold property of the Ramsey function for positive page counts. -/
def IsRamsey (R : ℕ → ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → ∀ N, R m n ≤ N ↔ Forces N m n

theorem shrink {V : Type} {col : V → V → Bool} {b : Bool} {m M : ℕ}
    (h : m ≤ M) (big : Book col b M) : Book col b m := by
  obtain ⟨f, hs, hp⟩ := big
  let e := (Function.Embedding.refl (Fin 3)).sumMap (Fin.castLEEmb h)
  exact ⟨e.trans f, hs, fun i j => hp i (Fin.castLEEmb h j)⟩

theorem monotone {R : ℕ → ℕ → ℕ} (hr : IsRamsey R)
    {m M n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ≤ M) :
    R m n ≤ R M n := by
  apply (hr m n hm hn _).mpr
  intro V inst hV col sym
  exact (((hr M n (hm.trans_le h) hn _).mp le_rfl) V hV col sym).imp_left (shrink h)

theorem tripartite (m n : ℕ) (hm : 0 < m) : ¬ Forces (3 * (n + 2)) m n := by
  intro force
  let V := Fin 3 × Fin (n + 2)
  let col : V → V → Bool := fun x y => decide (x.1 = y.1)
  have sym : ∀ x y, col x y = col y x := by
    intro x y
    simp only [col, eq_comm (a := x.1)]
  rcases force V (by simp [V]) col sym with ⟨f, hs, hp⟩ | ⟨f, hs, hp⟩
  · let g : Fin 3 → Fin 3 := fun i => (f (.inl i)).1
    have inj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have h := hs i j hne
      change (f (.inl i)).1 = (f (.inl j)).1 at hij
      simp [col, hij] at h
    let j : Fin m := ⟨0, hm⟩
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj (f (.inr j)).1
    change (f (.inl i)).1 = (f (.inr j)).1 at hi
    have h := hp i j
    simp [col, hi] at h
  · have onePart : ∀ u, (f u).1 = (f (.inl 0)).1 := by
      rintro (i | j)
      · by_cases h : i = 0
        · subst i
          rfl
        · exact of_decide_eq_true (hs i 0 h)
      · exact (of_decide_eq_true (hp 0 j)).symm
    have inj : Function.Injective (fun u => (f u).2) := by
      intro x y h
      exact f.injective (Prod.ext ((onePart x).trans (onePart y).symm) h)
    have h := Fintype.card_le_of_injective _ inj
    simp only [Vertices, Fintype.card_sum, Fintype.card_fin] at h
    omega

/-- Upper half of Theorem 1.1 for spine size three, with t the cube root of α. -/
def DFLUpper (R : ℕ → ℕ → ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (R ⌈t ^ 3 * n⌉₊ n : ℝ) ≤ (max 3 ((1 + t) ^ 3) + ε) * n

/-- A finite lower bound and the matching asymptotic upper bound for the floor. -/
theorem crossover (R : ℕ → ℕ → ℕ) (hr : IsRamsey R) (upper : DFLUpper R)
    (x : ℝ) (hx : 0 < x) (hc : x ^ 3 = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      3 * n + 7 ≤ R ⌊(x - 1) ^ 3 * n⌋₊ n ∧
      (R ⌊(x - 1) ^ 3 * n⌋₊ n : ℝ) ≤ (3 + ε) * n := by
  have ht : 0 < x - 1 := by
    by_contra! h
    linarith [pow_le_pow_left₀ hx.le (show x ≤ 1 by linarith) 3]
  have ht' : x - 1 ≤ 1 := by
    by_contra! h
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ x by linarith) 3]
  obtain ⟨N, bound⟩ := upper (x - 1) ht ht' ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (x - 1) ^ 3)
  refine ⟨max N (M + 1), ?_⟩
  intro n hn
  obtain ⟨hN, hmn⟩ := max_le_iff.mp hn
  have hn' : 0 < n := by omega
  have hm : 0 < ⌊(x - 1) ^ 3 * n⌋₊ := by
    apply Nat.floor_pos.mpr
    rw [mul_comm]
    exact (div_le_iff₀ (pow_pos ht 3)).mp
      (hM.le.trans (Nat.cast_le.mpr (show M ≤ n by omega)))
  constructor
  · have h := mt (hr _ n hm hn' _).mp (tripartite _ n hm)
    omega
  · have h := bound n hN
    rw [show 1 + (x - 1) = x by linarith, hc, max_self] at h
    exact le_trans (Nat.cast_le.mpr (monotone hr hm hn' (Nat.floor_le_ceil _))) h

end TriangleBooks
