import Region
import Pass18From5
import Pass18From10
import Pass18From21
import Pass18From44
import Pass18From101

/-! With 18 passes, five independently checked tables suffice.
A single quadratic bound handles the unbounded end. -/
namespace Prophet58.Support.Region
open Real IID Finset MeasureTheory
attribute [local irreducible] Lag.window Skew.residual Dilation.budget Examples.pending
  Reduction.pending
set_option maxHeartbeats 2400000
set_option maxRecDepth 8400

variable {k m n : ℕ}

theorem eighteen (hk : 5 ≤ k) : ratioInf k (k+17+1) < ratioInf k (k+17) := by
  by_cases large : 252 ≤ k
  · exact many (by omega) (by omega) (by omega)
  apply sub_pos.mp
  by_cases b5 : k ≤ 9
  · exact lt_of_le_of_lt (by positivity) (Pass18From5.interval (by omega) b5)
  by_cases b10 : k ≤ 20
  · exact lt_of_le_of_lt (by positivity) (Pass18From10.interval (by omega) b10)
  by_cases b21 : k ≤ 43
  · exact lt_of_le_of_lt (by positivity) (Pass18From21.interval (by omega) b21)
  by_cases b44 : k ≤ 100
  · exact lt_of_le_of_lt (by positivity) (Pass18From44.interval (by omega) b44)
  exact lt_of_le_of_lt (by positivity) (Pass18From101.interval (by omega) (by omega))

theorem strict_outside (hk : 1 ≤ k) (hn : k ≤ n)
    (h : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∉ pending) :
    ratioInf k (n+1) < ratioInf k n := by
  by_cases a : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∈ Reduction.pending
  · have f : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∈ finished :=
      Classical.byContradiction fun s => h (mem_sdiff.mpr ⟨a,s⟩)
    rw [finished,mem_sdiff,part,mem_union,mem_row,mem_strip] at f
    rcases f.1 with b|b
    · rw [show n=k+17 by omega]
      exact eighteen b.1.1
    exact many hn (by omega) (by omega)
  exact Reduction.strict_outside hk hn a

theorem reduces (f : ℝ → ℝ → Prop)
    (lt : ∀ x y, x < y → f x y) :
    (∀ i t : ℕ, 1 ≤ i → i ≤ t → f (ratioInf i (t+1)) (ratioInf i t)) ↔
    (∀ i b : ℕ, (⟨i,b⟩ : Σ _k : ℕ, ℕ) ∈ pending →
       f (ratioInf i (i+b)) (ratioInf i (i+b-1))) := by
  constructor
  · intro all i b h
    have w := (mem_sdiff.mp h).1
    rw [Reduction.pending] at w
    have w := (mem_sdiff.mp w).1
    rw [Examples.pending] at w
    obtain ⟨⟨l,_,v,_⟩,_⟩ := Lag.mem_window.mp (mem_sdiff.mp w).1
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
end Prophet58.Support.Region

