import Row18
import ClockSixtyFiveComparison

/-! Restrict the earlier reduction to the complement of the two
rectangles covered for the first time by the 6200-pass table.
The two coordinates are selections and passes in the longer game. -/
namespace Prophet58.Support.ClockScope
open Finset MeasureTheory IID Encounter.Wait.Integer
attribute [local irreducible] Lag.window Skew.residual Dilation.budget Examples.pending
  Reduction.pending Region.pending
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
set_option Elab.async false

def first : Finset (Σ _k : ℕ, ℕ) := (Icc 64 66).sigma (fun _ => Icc 6100 6399)
def last : Finset (Σ _k : ℕ, ℕ) := (Icc 67 68).sigma (fun _ => Icc 6200 6399)
def covered := first ∪ last
def pending := Region.pending \ covered

variable {k m t : ℕ}

theorem mem : (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ covered ↔
    ((64 ≤ k ∧ k ≤ 66) ∧ 6100 ≤ m ∧ m ≤ 6399) ∨
    ((67 ≤ k ∧ k ≤ 68) ∧ 6200 ≤ m ∧ m ≤ 6399) := by
  simp only [covered,first,last,mem_union,mem_sigma,mem_Icc]

theorem in_window : covered ⊆ Region.pending := by
  rintro ⟨i,j⟩ h
  rw [mem] at h
  have l : i ≤ 625 := by omega
  have u := Nat.mul_le_mul_right j l
  have b : Dilation.budget i = 6400 := by
    have v : i=64 ∨ i=65 ∨ i=66 ∨ i=67 ∨ i=68 := by omega
    rcases v with rfl | rfl | rfl | rfl | rfl <;> unfold Dilation.budget <;> decide +kernel
  rw [Region.pending,mem_sdiff,Reduction.pending,mem_sdiff,Examples.pending,mem_sdiff,
    Lag.mem_window,Examples.mem,Reduction.mem,Region.finished,mem_sdiff,Region.part,
    mem_union,Region.mem_row,Region.mem_strip,Examples.mem]
  unfold Skew.remaining
  omega

theorem size : pending.card = 11295090 := by
  have d : Disjoint first last := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ a b
    simp only [first,last,mem_sigma,mem_Icc] at a b
    omega
  have c : covered.card = 1300 := by
    rw [covered,card_union_of_disjoint d,first,last,card_sigma,card_sigma]
    simp only [Nat.card_Icc,sum_const,nsmul_eq_mul]
    decide +kernel
  rw [pending,card_sdiff in_window,Region.size,c]

theorem comparison (h : (⟨k,t+1-k⟩ : Σ _k : ℕ, ℕ) ∈ covered) :
    ratioInf k (t+1) < ratioInf k t := by
  have a : seededValue (Measure.dirac ()) k (t+1) < seededValue (Measure.dirac ()) k t := by
    rcases mem.mp h with r|r
    · have e := ClockSixtyFive.earlier (K:=k) (T:=t) (Measure.dirac ()) (Measure.dirac ())
        (by omega) (by omega) (by omega)
      exact sub_pos.mp (lt_of_le_of_lt (by positivity) e)
    have e := ClockSixtyFive.all_later (K:=k) (T:=t) (Measure.dirac ()) (Measure.dirac ())
      (by omega) (by omega) (by omega)
    exact sub_pos.mp (lt_of_le_of_lt (by positivity) e)
  rwa [seeded_original,seeded_original] at a

theorem reduces (f : ℝ → ℝ → Prop) (lt : ∀ x y, x < y → f x y) :
    (∀ i t : ℕ, 1 ≤ i → i ≤ t → f (ratioInf i (t+1)) (ratioInf i t)) ↔
    (∀ i b : ℕ, (⟨i,b⟩ : Σ _k : ℕ, ℕ) ∈ pending →
        f (ratioInf i (i+b)) (ratioInf i (i+b-1))) := by
  rw [Region.reduces f lt]
  constructor
  · exact fun all i b h => all i b (mem_sdiff.mp h).1
  intro all i b h
  by_cases a : (⟨i,b⟩ : Σ _k : ℕ, ℕ) ∈ covered
  · have v := mem.mp a
    have eq : i+b-1+1=i+b := by omega
    have g := comparison (k:=i) (t:=i+b-1) (by rwa [show i+b-1+1-i=b by omega])
    rw [eq] at g
    exact lt _ _ g
  exact all i b (mem_sdiff.mpr ⟨h,a⟩)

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
    (hk : 1 ≤ k) (ht : k ≤ t) (h : (⟨k,t+1-k⟩ : Σ _k : ℕ, ℕ) ∉ pending) :
    seededValue ν' k (t+1) < seededValue ν k t := by
  rw [seeded_original,seeded_original]
  by_cases a : (⟨k,t+1-k⟩ : Σ _k : ℕ, ℕ) ∈ Region.pending
  · exact comparison (Classical.byContradiction fun s => h (mem_sdiff.mpr ⟨a,s⟩))
  exact Region.strict_outside hk ht a

#print axioms size
#print axioms weak_problem
#print axioms strict_problem
#print axioms outside_seeds
end Prophet58.Support.ClockScope
