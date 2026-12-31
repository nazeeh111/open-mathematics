import Examples
import Lag.Original

/-! Remove the certified intervals from the earlier reduction. -/
namespace Prophet58.Support.Examples
open Real IID MeasureTheory Finset
attribute [local irreducible] Lag.window Skew.residual Dilation.budget
set_option maxHeartbeats 4400000
set_option maxRecDepth 6200

def finished : Finset (Σ _k : ℕ, ℕ) :=
  (Icc 5 6 ∪ Icc 26 40).sigma (fun _ => ({18} : Finset ℕ))

def pending := Lag.window \ finished

variable {k m n : ℕ}
theorem mem : (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ finished ↔
    ((5 ≤ k ∧ k ≤ 6) ∨ (26 ≤ k ∧ k ≤ 40)) ∧ m = 18 := by
  simp only [finished,mem_sigma,mem_union,mem_Icc,mem_singleton]

theorem in_window : finished ⊆ Lag.window := by
  rintro ⟨i,j⟩ h
  obtain ⟨v,rfl⟩ := mem.mp h
  rw [Lag.mem_window]
  have b : ∀ u ∈ List.range 41, u < 5 ∨ 18 < Dilation.budget u := by
    have z : (List.range 41).all (fun i => decide (i < 5 ∨ 18 < Dilation.budget i)) = true := by
      unfold Dilation.budget
      decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using z
  have w := b i (List.mem_range.mpr (by omega))
  unfold Skew.remaining
  omega

theorem size : pending.card = 11321268 := by
  have a : finished.card = 17 := by
    rw [finished,card_sigma]
    simp only [card_singleton,sum_const,nsmul_eq_mul,mul_one]
    decide +kernel
  rw [pending,Finset.card_sdiff in_window,Lag.card_window,a]

theorem strict_outside (hk : 1 ≤ k) (hn : k ≤ n)
    (h : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∉ pending) :
    ratioInf k (n+1) < ratioInf k n := by
  by_cases a : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∈ Lag.window
  · have f : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∈ finished :=
      Classical.byContradiction fun s => h (mem_sdiff.mpr ⟨a,s⟩)
    obtain ⟨lo,hi⟩ := mem.mp f
    rw [show n+1=k+18 by omega,show n=k+17 by omega]
    exact smaller lo
  exact Lag.outside hk hn a

theorem reduces (f : ℝ → ℝ → Prop)
    (lt : ∀ x y, x < y → f x y) :
    (∀ i t : ℕ, 1 ≤ i → i ≤ t → f (ratioInf i (t+1)) (ratioInf i t)) ↔
    (∀ i b : ℕ, (⟨i,b⟩ : Σ _k : ℕ, ℕ) ∈ pending →
       f (ratioInf i (i+b)) (ratioInf i (i+b-1))) := by
  constructor
  · intro all i b h
    obtain ⟨⟨l,_,v,_⟩,_⟩ := Lag.mem_window.mp (mem_sdiff.mp h).1
    have t := all i (i+b-1) (by omega) (by omega)
    rwa [show i+b-1+1=i+b by omega] at t
  intro all i t hi ht
  by_cases h : (⟨i,t+1-i⟩ : Σ _k : ℕ, ℕ) ∈ pending
  · have u := all i (t+1-i) h
    rwa [show i+(t+1-i)=t+1 by omega,Nat.add_sub_cancel] at u
  exact lt _ _ (strict_outside hi ht h)

theorem weak_problem :
    (∀ i t : ℕ, 1 ≤ i → i ≤ t → ratioInf i (t+1) ≤ ratioInf i t) ↔
    (∀ i b : ℕ, (⟨i,b⟩ : Σ _k : ℕ, ℕ) ∈ pending →
        ratioInf i (i+b) ≤ ratioInf i (i+b-1)) :=
  reduces (· ≤ ·) (fun _ _ h => h.le)

theorem strict_problem :
    (∀ i t : ℕ, 1 ≤ i → i ≤ t → ratioInf i (t+1) < ratioInf i t) ↔
    (∀ i b : ℕ, (⟨i,b⟩ : Σ _k : ℕ, ℕ) ∈ pending →
        ratioInf i (i+b) < ratioInf i (i+b-1)) :=
  reduces (· < ·) (fun _ _ h => h)

theorem outside_seeds {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hk : 1 ≤ k) (hn : k ≤ n) (h : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∉ pending) :
    seededValue ν' k (n+1) < seededValue ν k n := by
  rw [seeded_original,seeded_original]
  exact strict_outside hk hn h

#print axioms size
#print axioms weak_problem
#print axioms strict_problem
#print axioms outside_seeds
end Prophet58.Support.Examples
