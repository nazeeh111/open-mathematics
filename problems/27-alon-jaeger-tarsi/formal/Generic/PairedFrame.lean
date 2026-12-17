import Generic.PairExpansion

/-!
# Sampling the paired systems at eleven
-/

noncomputable section
namespace AJT.Weights.Path.Paired
open Finset Polynomial

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def curve (B : Fin 5 → Fin 5 → Fin 3 → ℤ) (a : Fin 5) (i : Fin 3) :=
  interp (fun j => (B j a i : ℝ))

lemma curve_at (B : Fin 5 → Fin 5 → Fin 3 → ℤ) (j : Fin 5) :
    evalDir (curve B) (node j) = (fun a i => (B j a i : ℝ)) := by
  funext a i
  exact interp_at _ _

theorem system {q : ℤ} (hq : 0 < q)
    (z : ℝ) (ne : z ≠ 2) (eq : C z 6 = C z 5)
    (c e : ℕ → ℤ) (good : ∀ i, i ≤ 5 → |(q : ℝ)*C z i - c i| ≤ e i)
    (B : Fin 5 → Fin 5 → Fin 3 → ℤ) (W : Fin 5 → Witness 5 4)
    (ok : ∀ j : Fin 5, check q c e (↑(j.val+1)) (B j) (W j) = true) :
    Nonempty (Frame (ZMod 11) (Fin (1024+5) × Slot) (Space × Fin 1024)) := by
  have deg (a : Fin 5) (i : Fin 3) : (curve B a i).natDegree ≤ 5 := by
    simpa using degree_interp (fun j => (B j a i : ℝ))
  refine make_frame (by decide) (wave z) (wave_mean z (h:=5) rfl eq ne) (wave_zero z)
    label (path (curve B)) (degree_path _ deg) ?_ ?_
  · intro t
    rw [at_path]
    exact full _
  apply positive_half (p:=11) (h:=5) rfl
  intro j
  have initial := at_integer hq z c e good (↑(j.val+1)) (B j) (W j) (ok j)
  rw [← curve_at B j] at initial
  apply (open_feasible z _ (curve B) (node j) initial).imp
  intro t ht
  rw [at_path]
  exact balance eq ht

#print axioms system
end AJT.Weights.Path.Paired
