import Legendre

/-!
Coefficient implications for a primitive power. Input: after subtracting
column zero, each difference polynomial is a multiple of Phi_9 (or
Phi_3), expressed as equality on triples of positions. Output: the
ordinary column margins agree modulo 3 and two possible residual
actions force the reflection tested by the independent enumerations.
-/
namespace Legendre.Harmonic

abbrev J := ZMod 37
abbrev Nine := Fin 9
abbrev Three := Fin 3

def triple (g : Nine → ℤ) (k : Nine) : ℤ := g k + g (k+3) + g (k+6)
def total (g : Nine → ℤ) : ℤ := triple g 0 + triple g 1 + triple g 2
def repeats (g : Nine → ℤ) : Prop := ∀ k, g k = g (k+3)
def centered {D : Type} (a : D → J → ℤ) (j : J) (i : D) := a i j - a i 0
def delta {D : Type} (a b : D → J → ℤ) (j : J) (i : D) :=
  centered a j i - centered b j i

theorem triple_div {g : Nine → ℤ} (h : repeats g) (k : Nine) :
    3 ∣ triple g k := by
  have h₁ := h k
  have h₂ := h (k+3)
  rw [add_assoc] at h₂
  have h₃ : (3:Nine)+3=6 := by decide
  rw [h₃] at h₂
  exact ⟨g k, by unfold triple; omega⟩

theorem column {a b : Nine → J → ℤ} (j : J) (h : repeats (delta a b j)) :
    3 ∣ (total (fun i => a i j) - total (fun i => b i j)) -
        (total (fun i => a i 0) - total (fun i => b i 0)) := by
  have u := triple_div h 0
  have v := triple_div h 1
  have w := triple_div h 2
  have eq : (total (fun i => a i j) - total (fun i => b i j)) -
      (total (fun i => a i 0) - total (fun i => b i 0)) = total (delta a b j) := by
    simp only [total, triple, delta, centered]
    ring
  rw [eq]
  exact dvd_add (dvd_add u v) w

def perm (a : Nine → J → ℤ) (u : Nine) : Nine → J → ℤ := fun i j => a (u*i) j

theorem inversion {a : Nine → J → ℤ} (j : J)
    (h : repeats (delta a (perm a 8) j))
    (center : triple (fun i => a i 0) 1 = triple (fun i => a i 0) 2) :
    3 ∣ triple (fun i => a i j) 1 - triple (fun i => a i j) 2 := by
  have d := triple_div h 1
  change 3 ∣ delta a (perm a 8) j 1 + delta a (perm a 8) j 4 +
    delta a (perm a 8) j 7 at d
  change a 1 0 + a 4 0 + a 7 0 = a 2 0 + a 5 0 + a 8 0 at center
  change 3 ∣ (a 1 j + a 4 j + a 7 j) - (a 2 j + a 5 j + a 8 j)
  change 3 ∣ (a 1 j - a 1 0 - (a 8 j - a 8 0)) +
    (a 4 j - a 4 0 - (a 5 j - a 5 0)) + (a 7 j - a 7 0 - (a 2 j - a 2 0)) at d
  omega

theorem cycle {a : Nine → J → ℤ} (j : J)
    (h : repeats (delta a (perm a 4) j))
    (center : triple (fun i => a i 0) 1 = triple (fun i => a i 0) 2) :
    3 ∣ triple (fun i => a i j) 1 - triple (fun i => a i j) 2 := by
  have p := h 1
  have q := h 4
  have r := h 2
  have s := h 5
  let x := centered a j
  change x 1 - x 4 = x 4 - x 7 at p
  change x 4 - x 7 = x 7 - x 1 at q
  change x 2 - x 8 = x 5 - x 2 at r
  change x 5 - x 2 = x 8 - x 5 at s
  change a 1 0 + a 4 0 + a 7 0 = a 2 0 + a 5 0 + a 8 0 at center
  change 3 ∣ (a 1 j + a 4 j + a 7 j) - (a 2 j + a 5 j + a 8 j)
  dsimp [x, centered] at p q r s
  exact ⟨(a 1 j - a 1 0) - (a 2 j - a 2 0), by omega⟩

theorem three {a : Three → J → ℤ} (j : J)
    (h : ∀ i : Three, delta a (fun t d => a (2*t) d) j i =
      delta a (fun t d => a (2*t) d) j 0)
    (center : a 1 0 = a 2 0) : a 1 j = a 2 j := by
  have k := h 1
  change (a 1 j - a 1 0) - (a 2 j - a 2 0) =
    (a 0 j - a 0 0) - (a 0 j - a 0 0) at k
  omega

end Legendre.Harmonic
