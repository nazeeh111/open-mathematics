import Direct.PolyStrict

/-! Independent statements of the estimates used for the list theorem. -/

open Finset Direct.PolySign Direct.PolyFlip
noncomputable section
namespace CheckPolynomial

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

theorem extremal (hd : 1 ≤ d) (p : Polynomial ℝ) (deg : p.natDegree ≤ d)
    (a : ℝ) (cost : 0 ≤ a) (unit : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → |p.eval v| ≤ a) :
    -(p.coeff 1) ≤ 8 * (d : ℝ)^2 * a :=
  endpoint_bound hd p deg cost unit

theorem select (l : ℕ) (good : 1 ≤ l) :
    ∃ (m : ℕ) (q : Polynomial ℝ), 1 ≤ m ∧ m^2 ≤ 12*l ∧ q.natDegree ≤ m ∧
      q.eval 0 = 0 ∧ q.eval 1 = 1 ∧
      ∀ v : ℝ, 0 ≤ v → v ≤ l → 0 ≤ q.eval v ∧ q.eval v ≤ 1 :=
  selector_exists l good

theorem drops (hd : 1 ≤ d) (h : (I → Bool) → ℝ) (deg : DegreeLE d h)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h₀ : ∀ z, |h z| ≤ a) (x : I → Bool) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 96 * (d : ℝ)^2 * a / b ∧
      ∀ z, b ≤ h x - h z → 1 ≤ ∑ i ∈ univ.filter (fun i => z i ≠ x i), w i :=
  gap_cover hd deg x ha hb h₀

variable {J : Type} [Fintype J] [Nonempty J]

omit [Nonempty J] in
theorem allPeaks (hd : 1 ≤ d) (p : J → (I → Bool) → ℝ)
    (deg : ∀ j, DegreeLE d (p j)) (x : I → Bool) (live : ∀ j, p j x ≠ 0)
    (best : ∀ v, |∏ j, p j v| ≤ |∏ j, p j x|) (b : ℝ) (hb : 0 < b) :
    Protects (signs p) x (Fintype.card J * expense d (Fintype.card J * d) b) :=
  joint_cost hd deg live best hb

/-- Coefficient input, with no strictness or margin hypothesis. -/
theorem accepted (hd : 1 ≤ d) (family : J → Finset (Finset I))
    (coeff : J → Finset I → ℝ) (small : ∀ j, ∀ E ∈ family j, E.card ≤ d)
    (pins : Finset I) (word : I → Bool) :
    let votes := fun (z : I → Bool) (j : J) =>
      0 < ∑ E ∈ family j, coeff j E * ∏ i ∈ E, if z i then (1 : ℝ) else 0
    ∃ x : I → Bool, (∀ i ∈ pins, x i = word i) ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) ≤ (768 * (d : ℝ) * (d + 1) + max 192 (384 * (d : ℝ)^2 * 4608^d))
        * (d : ℝ)^(d+1) * (Fintype.card J : ℝ)^(d+2) ∧
      ∀ z, (∀ i ∈ pins, z i = word i) → votes z ≠ votes x →
        1 ≤ ∑ i ∈ univ.filter (fun i => z i ≠ x i), w i := by
  exact sign_map hd (fun j => of_multilinear (family j) (coeff j) (small j))
    id pins word

end CheckPolynomial

#print axioms CheckPolynomial.extremal
#print axioms CheckPolynomial.select
#print axioms CheckPolynomial.drops
#print axioms CheckPolynomial.allPeaks
#print axioms CheckPolynomial.accepted
