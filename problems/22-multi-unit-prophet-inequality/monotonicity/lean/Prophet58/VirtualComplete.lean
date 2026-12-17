import Prophet58.VirtualBound
import Prophet58.Seed

/-! A finite comparison with a fully specified optimization over binary
trees. Both online and offline quantities use the original product law. -/
namespace Prophet58
noncomputable section
open Real

namespace Virtual

def excess (k N : ℕ) := minimum (k-1) (N-k-2)
def size (k N : ℕ) := √((k:ℝ)*(N-k:ℝ)/N)
def loss (k N : ℕ) := (k:ℝ)*(1-val k N)

variable {k N : ℕ}

theorem parameters (hk : 1 ≤ k) (hn : k+2 ≤ N) :
    ∃ i j : ℕ, k=i+1 ∧ N=i+j+3 :=
  ⟨k-1,N-k-2,by omega,by omega⟩

theorem exact_size (i j : ℕ) :
    size (i+1) (i+j+3) = scale i j := by
  unfold size scale
  push_cast
  rw [show (i:ℝ)+j+3-(i+1)=j+2 by ring]

theorem exact_excess (i j : ℕ) :
    excess (i+1) (i+j+3) = minimum i j := by
  unfold excess
  rw [show i+j+3-(i+1)-2=j by omega, Nat.add_sub_cancel]

theorem finite (hk : 1 ≤ k) (hn : k+2 ≤ N) :
    0 ≤ excess k N ∧ excess k N ≤ loss k N ∧
    loss k N ≤ min (size k N/2) (excess k N + √(size k N)) := by
  obtain ⟨i,j,rfl,rfl⟩ := parameters hk hn
  rw [loss,exact_size,exact_excess,Nat.cast_succ]
  exact comparison i j

end Virtual

namespace IID
open Virtual
variable {k N n : ℕ}

theorem virtual_loss (hk : 1 ≤ k) (hn : k+2 ≤ N) :
    let C := (k:ℝ)*(1-ratioInf k N)
    0 ≤ excess k N ∧ excess k N ≤ C ∧
    C ≤ min (size k N/2) (excess k N + √(size k N)) := by
  rw [original (by omega : k ≤ N)]
  exact Virtual.finite hk hn

theorem virtual_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hk : 1 ≤ k) (hn : k+2 ≤ N) :
    let C := (k:ℝ)*(1-seededValue ν k N)
    0 ≤ excess k N ∧ excess k N ≤ C ∧
    C ≤ min (size k N/2) (excess k N + √(size k N)) := by
  rw [seeded_original]
  exact virtual_loss hk hn

/-- Transferring the two errors between separately minimized ratios. -/
theorem virtual_change (hk : 1 ≤ k) (hn : k+2 ≤ n) (hN : k+2 ≤ N) :
    let v := (k:ℝ)*(ratioInf k n - ratioInf k N)
    let d := excess k N - excess k n
    d - √(size k n) ≤ v ∧ v ≤ d + √(size k N) := by
  obtain ⟨_,x,y⟩ := virtual_loss hk hn
  obtain ⟨_,w,z⟩ := virtual_loss hk hN
  have xn := y.trans (min_le_right _ _)
  have xN := z.trans (min_le_right _ _)
  dsimp only
  constructor <;> linarith only [x,xn,w,xN]

end IID
end
end Prophet58
