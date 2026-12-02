import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The Boolean degree bound for the shifted exponents in the Moore moments. -/
namespace APNMoment

private def value (s : Finset ℕ) := ∑ j ∈ s, 2 ^ j

private theorem weight_value (s : Finset ℕ) : (value s).bitIndices.length = s.card := by
  have hs := Nat.bitIndices_twoPowsum s.sort_sorted_lt
  have hsum := List.sum_toFinset (fun i : ℕ => 2 ^ i) (s.sort_nodup (· ≤ ·))
  simp at hsum
  unfold value
  rw [hsum, hs, Finset.length_sort]

private def evenBits (m : ℕ) := (Finset.range m).image (fun j => 2*j)

private theorem sum_even (m : ℕ) : 3 * value (evenBits m) + 1 = 2^(2*m) := by
  unfold evenBits value
  rw [Finset.sum_image (fun a _ b _ h => by omega)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show 2*(m+1) = 2*m+2 by omega, pow_add]
    omega

private theorem erase_value {s : Finset ℕ} {j : ℕ} (hj : j ∈ s) :
    value (s.erase j) + 2^j = value s :=
  Finset.sum_erase_add _ _ hj

/-- For all positive odd half-degrees in the Moore argument, the exact
shifted exponent has at most m-2 binary digits equal to one. -/
theorem shifted_weight (m i : ℕ) (hm : Odd m) (hsize : 5 ≤ m)
    (hi : 1 ≤ i) (hib : i ≤ m-3) :
    ((2^(2*m)-1)/3 + (2^m + 2^(m-1) - 1 - 2^i)).bitIndices.length ≤ m-2 := by
  obtain ⟨h, he⟩ := hm
  let j := (i+1)/2
  have hj : 1 ≤ j ∧ j < h := by dsimp [j]; omega
  let s := evenBits m
  let s₁ := s.erase 0
  let s₂ := s₁.erase (2*h)
  let s₃ := s₂.erase (2*(h+1))
  let s₄ := s₃.erase (2*j)
  have mem_even : ∀ u, u < m → 2*u ∈ s := by
    intro u hu
    exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, rfl⟩
  have e₀ : 0 ∈ s := by simpa using mem_even 0 (by omega)
  have e₁ : 2*h ∈ s₁ := Finset.mem_erase.mpr ⟨by omega, mem_even h (by omega)⟩
  have e₂ : 2*(h+1) ∈ s₂ := by
    simp only [s₂, s₁, Finset.mem_erase]
    exact ⟨by omega, by omega, mem_even (h+1) (by omega)⟩
  have e₃ : 2*j ∈ s₃ := by
    simp only [s₃, s₂, s₁, Finset.mem_erase]
    exact ⟨by omega, by omega, by omega, mem_even j (by omega)⟩
  have c₀ := Finset.card_erase_add_one e₀
  have c₁ := Finset.card_erase_add_one e₁
  have c₂ := Finset.card_erase_add_one e₂
  have c₃ := Finset.card_erase_add_one e₃
  have cs : s.card = m := by
    have inj : Function.Injective (fun u : ℕ => 2*u) := by
      intro a b hab
      change 2*a = 2*b at hab
      omega
    exact (Finset.card_image_of_injective _ inj).trans (Finset.card_range m)
  change s₁.card+1=s.card at c₀
  change s₂.card+1=s₁.card at c₁
  change s₃.card+1=s₂.card at c₂
  change s₄.card+1=s₃.card at c₃
  have card₄ : s₄.card+4 = m := by omega
  have sums : value s₄ + 2^(2*j) + 2^(2*(h+1)) + 2^(2*h) + 1 = value s := by
    rw [show value s₄ + 2^(2*j) = value s₃ from erase_value e₃,
      show value s₃ + 2^(2*(h+1)) = value s₂ from erase_value e₂,
      show value s₂ + 2^(2*h) = value s₁ from erase_value e₁]
    exact erase_value e₀
  have scaledSum := sum_even m
  change 3*value s+1=2^(2*m) at scaledSum
  have hdiv : (2^(2*m)-1)/3=value s := by omega
  let t := insert (m+2) s₄
  have noOdd : ∀ x ∈ s₄, x%2=0 := by
    intro x hx
    have hx' : x ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2).2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx'
    omega
  have ht : m+2 ∉ s₄ := by intro hx; have := noOdd _ hx; omega
  have vt : value t = 2^(m+2)+value s₄ := Finset.sum_insert ht
  have ct : t.card = s₄.card+1 := Finset.card_insert_of_not_mem ht
  have hm1 : 2^(m-1)=2^(2*h) := by congr 1; omega
  have hp : 2^m=2^(2*h)*2 := by rw [show m=2*h+1 by omega, pow_succ]
  have hp1 : 2^(2*(h+1))=2^(2*h)*4 := by rw [show 2*(h+1)=2*h+2 by omega, pow_add]; rfl
  have hp2 : 2^(m+2)=2^m*4 := by rw [pow_add]; rfl
  have hle : 2^i ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2^m := Nat.two_pow_pos m
  rw [hdiv]
  by_cases hpar : 2*j=i
  · have hbit : 2^(2*j)=2^i := by rw [hpar]
    have hexp : value s + (2^m + 2^(m-1) - 1 - 2^i) = value t := by omega
    rw [hexp, weight_value]
    omega
  · have hbit : 2^(2*j)=2^i*2 := by rw [show 2*j=i+1 by dsimp [j] at *; omega, pow_succ]
    have hit : i ∉ t := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with hh | hh
      · omega
      · have := noOdd _ hh; dsimp [j] at hpar; omega
    have vz : value (insert i t) = 2^i + value t := Finset.sum_insert hit
    have hexp : value s + (2^m + 2^(m-1) - 1 - 2^i) = value (insert i t) := by omega
    rw [hexp, weight_value, Finset.card_insert_of_not_mem hit]
    omega

#print axioms shifted_weight
end APNMoment
