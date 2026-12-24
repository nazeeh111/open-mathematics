import Cubic.BicGraph
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The six-spin counterexample of Kripner, Rozhoň, Šámal, Šindelář and Zámečník
at t = 1/2. The matrix here is scaled by 2^17. Each edge is oriented
towards the endpoint of higher degree.
-/
noncomputable section
namespace Cubic.Irregular
open Finset Matrix

noncomputable def G : Edges (Fin 6) :=
  {(0,1),(1,2),(0,2),(3,1),(4,2),(5,2)}

theorem valid : G.Simple ∧ G.card = 6 ∧
    (∀ v, G.deg v = ![2,3,4,1,1,1] v) ∧
    (∀ e ∈ G, G.deg e.1 * G.deg e.2 ∣ 24) := by
  unfold Edges.Simple
  decide

noncomputable def entry (i j : Fin 6) : ℕ :=
  ![![65536, 196608, 33538048, 33570816, 8589934848, 8589934336],
    ![196608, 65536, 33570816, 33538048, 8589934336, 8589934848],
    ![33538048, 33570816, 8589926400, 8589942784, 2199023255488, 2199023255616],
    ![33570816, 33538048, 8589942784, 8589926400, 2199023255616, 2199023255488],
    ![8589934848, 8589934336, 2199023255488, 2199023255616, 562949953421307, 562949953421317],
    ![8589934336, 8589934848, 2199023255616, 2199023255488, 562949953421317, 562949953421307]] i j

noncomputable def M : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j => (entry i j : ℝ)

theorem positive (i j : Fin 6) : 0 < M i j := by
  have h : ∀ i j, 0 < entry i j := by decide
  exact Nat.cast_pos.mpr (h i j)

theorem symmetric (i j : Fin 6) : M i j = M j i := by
  have h : ∀ i j, entry i j = entry j i := by decide
  exact congrArg Nat.cast (h i j)

/-- The amplitude and the two coordinates of the signed vectors scaled by 256. -/
noncomputable def a : Fin 6 → ℤ := ![1,1,256,256,65536,65536]
noncomputable def b : Fin 6 → ℤ := ![256,-256,64,-64,-1,1]
noncomputable def c : Fin 6 → ℤ := ![0,0,64,-64,2,-2]

theorem interaction (i j : Fin 6) :
    M i j = 131072 * (a i : ℝ) * a j - (b i : ℝ) * b j - (c i : ℝ) * c j := by
  have h : ∀ i j, (entry i j : ℤ) = 131072 * a i * a j - b i * b j - c i * c j := by
    decide
  simpa only [Int.cast_natCast,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using
    congrArg (Int.cast : ℤ → ℝ) (h i j)

/-- The edge product on the irregular side after raising to the 24th power. -/
noncomputable def comparison : ℝ :=
  ∏ e ∈ G, Z (bip (G.deg e.1) (G.deg e.2)) M ^ (24 / (G.deg e.1 * G.deg e.2))

end Cubic.Irregular
