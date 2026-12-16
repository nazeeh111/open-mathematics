import RealPalletLoading
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometry of the cyclic grid construction. Coordinates are integral.
The final theorem uses the same real-coordinate predicate as the problem. -/
namespace PalletLoading

/-- Rotations are chosen separately for the n indexed tiles. -/
def RealPacks (W H a b n : ℕ) : Prop :=
  ∃ w h : Fin n → ℤ, (∀ i, (w i = a ∧ h i = b) ∨ (w i = b ∧ h i = a)) ∧
    ∃ x y, Fits (fun k : ℤ => (k : ℝ)) (fun u k => u + (k : ℝ))
      W H w h x y

namespace Cyclic

/-- Counts in the prefix of 1^T 0^R 1^T 0^R, with L = T + R. -/
def ones (L T z : ℕ) : ℤ :=
  (min z T : ℕ) + ((min (z-L) T : ℕ) : ℤ)

def zeros (L T z : ℕ) : ℤ := (z : ℤ) - ones L T z

/-- The same function computes the x-edge of column i in row j and,
with the complementary prefix, the y-edge of row i in column j. -/
def edge (f : ℕ → ℤ) (base extra i j : ℕ) : ℤ :=
  (i : ℤ) * base + (extra : ℤ) * (f (i+j) - f j)

def X (L T D d : ℕ) := edge (ones L T) D d
def Y (L T C e : ℕ) (i j : ℕ) := edge (zeros L T) C e j i

private theorem counts (L T : ℕ) (hT : T ≤ L) :
    Monotone (ones L T) ∧ Monotone (zeros L T) := by
  constructor <;> intro x y h <;> simp only [ones, zeros] <;> omega

theorem edge_mono {f : ℕ → ℤ} (hf : Monotone f) (B d j : ℕ) :
    Monotone (fun i => edge f B d i j) := by
  intro i k h
  unfold edge
  exact add_le_add (mul_le_mul_of_nonneg_right (by omega) (by omega))
    (mul_le_mul_of_nonneg_left (show f (i+j) - f j ≤ f (k+j) - f j from by
      have := hf (Nat.add_le_add_right h j)
      omega) (by omega))

private theorem crossing {f : ℕ → ℤ} {B d i j k l : ℕ}
    (hi : i < k) (bad : edge f B d k l < edge f B d (i+1) j) :
    f (k+l) - f (i+1+j) < f l - f j := by
  apply lt_of_not_ge
  intro hn
  have h₁ : ((↑(i+1 : ℕ)) : ℤ) * B ≤ (k : ℤ) * B :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h₂ : (d : ℤ) * (f (i+1+j)-f j) ≤ (d : ℤ) * (f (k+l)-f l) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  exact not_lt.mpr (add_le_add h₁ h₂) bad

/-- The separation argument uses only two monotone complementary
prefix counts. It also applies to balanced words on nonsquare arrays. -/
theorem prefix_separated {f g : ℕ → ℤ} (hf : Monotone f) (hg : Monotone g)
    (hs : ∀ z, g z = (z : ℤ) - f z)
    (D d C e : ℕ) {i j k l : ℕ} (hne : i ≠ k ∨ j ≠ l) :
    edge f D d (i+1) j ≤ edge f D d k l ∨ edge f D d (k+1) l ≤ edge f D d i j ∨
    edge g C e (j+1) i ≤ edge g C e l k ∨ edge g C e (l+1) k ≤ edge g C e j i := by
  have ordered (i j k l : ℕ) (hi : i < k) :
      edge f D d (i+1) j ≤ edge f D d k l ∨
      edge g C e (j+1) i ≤ edge g C e l k ∨ edge g C e (l+1) k ≤ edge g C e j i := by
    by_cases hx : edge f D d (i+1) j ≤ edge f D d k l
    · exact .inl hx
    have px := crossing hi (lt_of_not_ge hx)
    obtain hj|hj|hj := lt_trichotomy j l
    · by_cases hy : edge g C e (j+1) i ≤ edge g C e l k
      · exact .inr (.inl hy)
      have py := crossing hj (lt_of_not_ge hy)
      rw [Nat.add_comm l k, show j+1+i = i+1+j by omega] at py
      have a := hg hj.le
      have b := hf hi.le
      simp only [hs] at py a
      omega
    · subst l
      exact .inl (edge_mono hf D d j hi)
    · by_cases hy : edge g C e (l+1) k ≤ edge g C e j i
      · exact .inr (.inr hy)
      have py := crossing hj (lt_of_not_ge hy)
      have a := hf hj.le
      have b := hg hi.le
      have u : k+l < i+1+j := by
        apply lt_of_not_ge
        intro hh
        have := hf hh
        omega
      have v : j+i < l+1+k := by
        apply lt_of_not_ge
        intro hh
        have := hg hh
        omega
      rw [show j+i = k+l by omega, show l+1+k = i+1+j by omega] at py
      simp only [hs] at py b
      omega
  obtain hi|hi|hi := lt_trichotomy i k
  · rcases ordered i j k l hi with h|h|h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · subst k
    right; right
    rcases lt_or_gt_of_ne (show j ≠ l by omega) with h|h
    · exact .inl (edge_mono hg C e i h)
    · exact .inr (edge_mono hg C e i h)
  · rcases ordered k l i j hi with h|h|h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))

/-- Separation of arbitrary distinct macroblocks, including opposite
diagonals. No condition on the number of blocks or on the aspect ratio. -/
theorem separated (L T D d C e : ℕ) (hT : T ≤ L) {i j k l : ℕ} (hne : i ≠ k ∨ j ≠ l) :
    X L T D d (i+1) j ≤ X L T D d k l ∨ X L T D d (k+1) l ≤ X L T D d i j ∨
    Y L T C e i (j+1) ≤ Y L T C e k l ∨ Y L T C e k (l+1) ≤ Y L T C e i j := by
  obtain ⟨hf,hg⟩ := counts L T hT
  exact prefix_separated hf hg (fun _ => rfl) D d C e hne

theorem bounds (T R D d C e : ℕ) {i j : ℕ} (hi : i < T+R) (hj : j < T+R) :
    0 ≤ X (T+R) T D d i j ∧ 0 ≤ Y (T+R) T C e i j ∧
    X (T+R) T D d (i+1) j ≤ ↑(T*(D+d)+R*D) ∧
    Y (T+R) T C e i (j+1) ≤ ↑(R*(C+e)+T*C) := by
  obtain ⟨hf,hg⟩ := counts (T+R) T (by omega)
  have left : X (T+R) T D d 0 j = 0 := by simp [X, edge]
  have bottom : Y (T+R) T C e i 0 = 0 := by simp [Y, edge]
  have hx : ones (T+R) T (T+R+j) - ones (T+R) T j = T := by unfold ones; omega
  have hy : zeros (T+R) T (T+R+i) - zeros (T+R) T i = R := by unfold zeros ones; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (le_of_eq left.symm) (edge_mono hf D d j (Nat.zero_le i))
  · exact le_trans (le_of_eq bottom.symm) (edge_mono hg C e i (Nat.zero_le j))
  · apply le_trans (edge_mono hf D d j hi)
    dsimp only [edge]
    rw [hx]
    push_cast
    exact le_of_eq (by ring)
  · apply le_trans (edge_mono hg C e i hj)
    dsimp only [edge]
    rw [hy]
    push_cast
    exact le_of_eq (by ring)

def col (L j k : ℕ) : ℕ := if k < j then L + k - j else k - j

theorem slot (T R D d C e j k : ℕ) (hj : j < T+R) (hk : k < T+R) :
    let i := col (T+R) j k
    i < T+R ∧
    X (T+R) T D d (i+1) j = X (T+R) T D d i j + (↑(if k<T then D+d else D) : ℤ) ∧
    Y (T+R) T C e i (j+1) = Y (T+R) T C e i j + (↑(if k<T then C else C+e) : ℤ) := by
  let i := col (T+R) j k
  have hi : i < T+R := by unfold i col; split <;> omega
  have hsum : i+j = k ∨ i+j = T+R+k := by unfold i col; split <;> omega
  have hf : ones (T+R) T (i+1+j) = ones (T+R) T (i+j) + if k<T then 1 else 0 := by
    unfold ones
    split <;> omega
  have hg : zeros (T+R) T (j+1+i) = zeros (T+R) T (j+i) + if k<T then 0 else 1 := by
    unfold zeros
    rw [Nat.add_comm j i, show j+1+i=i+1+j by omega,hf]
    split <;> omega
  change i < _ ∧ _ ∧ _
  refine ⟨hi, ?_, ?_⟩
  · change edge _ D d (i+1) j = edge _ D d i j + _
    dsimp only [edge]
    rw [hf]
    split <;> push_cast <;> ring
  · change edge _ C e (j+1) i = edge _ C e j i + _
    dsimp only [edge]
    rw [hg]
    split <;> push_cast <;> ring

end Cyclic
end PalletLoading
