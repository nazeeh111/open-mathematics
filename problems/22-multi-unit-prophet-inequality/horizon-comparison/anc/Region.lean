import Narrow
import Comparison.Ratio

/-! Count two further parts of the residual window, the row M = 18
and the strip 8M+108 ≤ k < 8M+640 while 19 ≤ M < 57. -/
namespace Prophet58.Support.Region
open Finset
attribute [local irreducible] Lag.window Skew.residual Dilation.budget Examples.pending
  Reduction.pending
set_option maxHeartbeats 6400000
set_option maxRecDepth 9000

def shift (z : ℕ × ℕ) : Σ _k : ℕ, ℕ := ⟨8*z.1+z.2,z.1⟩
def strip := ((Icc 19 56 ×ˢ Icc 108 639) : Finset (ℕ × ℕ)).image shift
def row : Finset (Σ _k : ℕ, ℕ) := (Icc 5 783).sigma (fun _ => ({18} : Finset ℕ))
def part := row ∪ strip
def finished := part \ Examples.finished
def pending := Reduction.pending \ finished

variable {k m : ℕ}

theorem shifted : Function.Injective shift := by
  rintro ⟨i,j⟩ ⟨r,s⟩ h
  have b := congrArg Sigma.fst h
  have c := congrArg (fun z : Σ _k : ℕ, ℕ => z.2) h
  change 8*i+j=8*r+s at b
  change i=r at c
  exact Prod.ext c (show j=s by omega)

theorem mem_row : (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ row ↔ (5 ≤ k ∧ k ≤ 783) ∧ m = 18 := by
  simp only [row,mem_sigma,mem_singleton,mem_Icc]

theorem mem_strip : (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ strip ↔
    (19 ≤ m ∧ m ≤ 56) ∧ 8*m+108 ≤ k ∧ k ≤ 8*m+639 := by
  rw [strip,mem_image]
  constructor
  · rintro ⟨⟨i,j⟩,h,e⟩
    simp only [mem_product,mem_Icc] at h
    change (⟨8*i+j,i⟩ : Σ _k : ℕ, ℕ) = ⟨k,m⟩ at e
    cases e
    omega
  rintro ⟨v,u⟩
  refine ⟨(m,k-8*m),mem_product.mpr ⟨mem_Icc.mpr v,mem_Icc.mpr ?_⟩,?_⟩
  · change 108 ≤ k-8*m ∧ k-8*m ≤ 639
    omega
  change (⟨8*m+(k-8*m),m⟩ : Σ _k : ℕ, ℕ) = ⟨k,m⟩
  rw [Nat.add_sub_of_le (by omega : 8*m ≤ k)]

theorem in_window : finished ⊆ Reduction.pending := by
  rintro ⟨i,j⟩ h
  rw [finished,mem_sdiff,part,mem_union,mem_row,mem_strip] at h
  rw [Reduction.pending,mem_sdiff,Examples.pending,mem_sdiff,Lag.mem_window,Reduction.mem]
  have b : ∀ u ∈ List.range 1088, u < 5 ∨ 56 < Dilation.budget u := by
    have z : (List.range 1088).all (fun i => decide (i < 5 ∨ 56 < Dilation.budget i)) = true := by
      unfold Dilation.budget
      decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using z
  have w := b i (List.mem_range.mpr (by omega))
  have q := Nat.mul_le_mul_left i (show j ≤ 56 by omega)
  refine ⟨⟨⟨?_,by omega⟩,h.2⟩,by omega⟩
  unfold Skew.remaining
  omega

theorem size : pending.card = 11296390 := by
  have d : Disjoint row strip := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ a b
    rw [mem_row] at a
    rw [mem_strip] at b
    omega
  have s : Examples.finished ⊆ part := by
    rintro ⟨i,j⟩ h
    rw [Examples.mem] at h
    exact mem_union_left _ (mem_row.mpr (by omega))
  have a : row.card = 779 := by
    rw [row,card_sigma]
    simp only [card_singleton,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    decide +kernel
  have b : strip.card = 20216 := by
    rw [strip,card_image_of_injective _ shifted,card_product,Nat.card_Icc,Nat.card_Icc]
  have c : Examples.finished.card = 17 := by
    rw [Examples.finished,card_sigma]
    simp only [card_singleton,sum_const,nsmul_eq_mul,mul_one]
    decide +kernel
  rw [pending,card_sdiff in_window,Reduction.size,finished,card_sdiff s,part,
    card_union_of_disjoint d,a,b,c]

#print axioms size
end Prophet58.Support.Region
