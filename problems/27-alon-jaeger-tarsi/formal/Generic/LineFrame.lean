import Generic.Lines

/-!
# Sampling the two-dimensional systems
-/
namespace AJT.Weights.Path.Lines
open Finset Polynomial
noncomputable section
variable {n p h : ℕ}

def interpolate (B : Fin h → Fin n → Bool → ℤ) (base : Bool → Fin n)
    (a : Fin n) (i : Bool) : ℝ[X] :=
  if a = base false then Polynomial.C (if i then 0 else 1)
  else if a = base true then Polynomial.C (if i then 1 else 0)
  else interp (fun j => B j a i)

lemma interpolation_degree (B : Fin h → Fin n → Bool → ℤ) (base : Bool → Fin n)
    (a : Fin n) (i : Bool) : (interpolate B base a i).natDegree ≤ h := by
  unfold interpolate
  split
  · rw [natDegree_C]; exact Nat.zero_le _
  split
  · rw [natDegree_C]; exact Nat.zero_le _
  simpa using degree_interp (fun j => (B j a i : ℝ))

lemma interpolation_values (B : Fin h → Fin n → Bool → ℤ) (base : Bool → Fin n)
    (anchor : ∀ j b i, B j (base b) i = if b = i then 1 else 0)
    (j : Fin h) : evalDir (interpolate B base) (node j) =
      fun a i => (B j a i : ℝ) := by
  funext a i
  by_cases e : a = base false
  · subst a
    cases i <;> simp [evalDir,interpolate,anchor]
  by_cases f : a = base true
  · subst a
    cases i <;> simp [evalDir,interpolate,e,anchor]
  simp only [evalDir,interpolate,if_neg e,if_neg f,interp_at]

lemma interpolation_dual (B : Fin h → Fin n → Bool → ℤ) (base : Bool → Fin n)
    (diff : base true ≠ base false) (x : ℝ) :
    Dual (evalDir (interpolate B base) x) := by
  refine ⟨fun a b => if base b = a then 1 else 0,?_⟩
  intro i j
  simp only [ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
  cases i <;> cases j <;> simp [evalDir,interpolate,diff]

theorem system [Fact p.Prime] (odd : p = 2*h+1) {q : ℤ} (hq : 0 < q)
    (z : ℝ) (ne : z ≠ 2) (eq : C z (h+1) = C z h)
    (c e : ℕ → ℤ) (good : ∀ i, i ≤ h → |(q : ℝ)*C z i - c i| ≤ e i)
    (l : Fin n → ZMod p)
    (B : Fin h → Fin n → Bool → ℤ) (W : Fin h → Witness n 6)
    (base : Bool → Fin n) (diff : base true ≠ base false)
    (anchor : ∀ j b i, B j (base b) i = if b = i then 1 else 0)
    (ok : ∀ j : Fin h, check q c e (↑(j.val+1)) l (B j) (W j) = true) :
    Nonempty (Frame (ZMod p) (Fin (1024+h) × Fin n) (Bool × Fin 1024)) := by
  refine make_frame (by decide) (wave z) (wave_mean z odd eq ne) (wave_zero z) l
    (interpolate B base) (interpolation_degree B base) (interpolation_dual B base diff) ?_
  apply positive_half odd
  intro j
  apply Near.imp (P := fun y => Feasible (M z (↑(j.val+1)) l
    (evalDir (interpolate B base) y)) T)
  · apply open_feasible
    rw [interpolation_values B base anchor j]
    exact at_integer odd hq z c e good _ l (B j) (W j) (ok j)
  exact fun y h' => to_balanced odd eq _ _ _ h'

#print axioms system
end
end AJT.Weights.Path.Lines
