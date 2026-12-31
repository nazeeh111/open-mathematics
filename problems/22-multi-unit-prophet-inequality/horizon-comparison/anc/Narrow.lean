import Window
import LongFive

/-! Update the formal reduction. In the pass coordinate the new
interval is [2000,5899]. All larger budgets were already covered. -/
namespace Prophet58.Support.Reduction
open Real IID MeasureTheory Finset
attribute [local irreducible] Lag.window Skew.residual Dilation.budget Examples.pending
set_option maxHeartbeats 4400000
set_option maxRecDepth 6200

def finished : Finset (Σ _k : ℕ, ℕ) :=
  ({5} : Finset ℕ).sigma (fun _ => Icc 2000 5899)

def pending := Examples.pending \ finished

variable {k m n : ℕ}
theorem mem : (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ finished ↔
    k = 5 ∧ 2000 ≤ m ∧ m ≤ 5899 := by
  simp only [finished,mem_sigma,mem_Icc,mem_singleton]

theorem in_window : finished ⊆ Examples.pending := by
  rintro ⟨i,j⟩ h
  obtain ⟨rfl,lo,hi⟩ := mem.mp h
  rw [Examples.pending,mem_sdiff,Lag.mem_window,Examples.mem]
  have b : Dilation.budget 5 = 5900 := by
    unfold Dilation.budget
    decide +kernel
  unfold Skew.remaining
  omega

theorem size : pending.card = 11317368 := by
  have a : finished.card = 3900 := by
    rw [finished,card_sigma,sum_singleton,Nat.card_Icc]
  rw [pending,Finset.card_sdiff in_window,Examples.size,a]

theorem strict_outside (hk : 1 ≤ k) (hn : k ≤ n)
    (h : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∉ pending) :
    ratioInf k (n+1) < ratioInf k n := by
  by_cases a : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∈ Examples.pending
  · have f : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∈ finished :=
      Classical.byContradiction fun s => h (mem_sdiff.mpr ⟨a,s⟩)
    obtain ⟨rfl,lo,hi⟩ := mem.mp f
    exact LongFive.shorter (by omega)
  exact Examples.strict_outside hk hn a

theorem reduces (f : ℝ → ℝ → Prop)
    (lt : ∀ x y, x < y → f x y) :
    (∀ i t : ℕ, 1 ≤ i → i ≤ t → f (ratioInf i (t+1)) (ratioInf i t)) ↔
    (∀ i b : ℕ, (⟨i,b⟩ : Σ _k : ℕ, ℕ) ∈ pending →
       f (ratioInf i (i+b)) (ratioInf i (i+b-1))) := by
  constructor
  · intro all i b h
    have w := (mem_sdiff.mp h).1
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
end Prophet58.Support.Reduction

