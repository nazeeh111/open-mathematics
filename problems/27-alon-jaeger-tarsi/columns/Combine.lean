import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Maps

/-!
Combining variables using distinct indeterminate coefficients.
The index none is the common variable. For i in the set, some i
records a coefficient. Other indices remain ordinary variables.
-/
noncomputable section
namespace AJT.Combine
open MvPolynomial

variable {R ι : Type} [CommRing R] [DecidableEq ι]

def factor (J : Finset ι) (i : ι) : MvPolynomial (Option ι) R :=
  if i ∈ J then X (some i) * X none else X (some i)

def join (J : Finset ι) : MvPolynomial ι R →ₐ[R] MvPolynomial (Option ι) R :=
  aeval (factor J)

def separate : MvPolynomial (Option ι) R →ₐ[R] MvPolynomial ι R :=
  aeval (fun i => Option.elim i 1 X)

theorem retract (J : Finset ι) :
    (separate (R := R)).comp (join J) = AlgHom.id R (MvPolynomial ι R) := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : i ∈ J <;> simp [separate, join, factor, h]

theorem injective (J : Finset ι) :
    Function.Injective (join (R := R) J) := by
  apply Function.LeftInverse.injective (g := separate (R := R))
  intro f
  exact AlgHom.congr_fun (retract J) f

/-- In particular a nonzero polynomial on a kernel remains nonzero
modulo the combined equations in the polynomial ring. -/
theorem preserve (J : Finset ι) (L : Set (MvPolynomial ι R))
    {p : MvPolynomial ι R} (hp : p ∉ Ideal.span L) :
    join J p ∉ Ideal.span (join J '' L) := by
  let g : MvPolynomial (Option ι) R →+* MvPolynomial ι R := separate.toRingHom
  have he (q : MvPolynomial ι R) : g (join J q) = q :=
    AlgHom.congr_fun (retract J) q
  have hi : Ideal.span (join J '' L) ≤ (Ideal.span L).comap g := by
    apply Ideal.span_le.mpr
    rintro f ⟨q, hq, rfl⟩
    change g (join J q) ∈ Ideal.span L
    rw [he]
    exact Ideal.subset_span hq
  intro hj
  apply hp
  rw [← he p]
  exact hi hj

def blocked {S κ : Type} [CommRing S] (y : κ → S) : Ideal S :=
  Ideal.span {p | (∃ i, p = y i ^ 4) ∨ (∃ i j, p = y i ^ 3 * y j ^ 3)}

lemma fourth {S κ : Type} [CommRing S] (y : κ → S) (i : κ) :
    y i ^ 4 ∈ blocked y :=
  Ideal.subset_span (Or.inl ⟨i, rfl⟩)

lemma cubes {S κ : Type} [CommRing S] (y : κ → S) (i j : κ) :
    y i ^ 3 * y j ^ 3 ∈ blocked y :=
  Ideal.subset_span (Or.inr ⟨i, j, rfl⟩)

/-- Sending every variable to a multiple of a target variable
preserves the forbidden monomial ideal. The indices need not be distinct. -/
theorem send {S T κ τ : Type} [CommRing S] [CommRing T]
    (f : S →+* T) (y : κ → S) (z : τ → T)
    (h : ∀ i, ∃ j a, f (y i) = a * z j)
    {p : S} (hp : p ∈ blocked y) : f p ∈ blocked z := by
  suffices hs : blocked y ≤ (blocked z).comap f from hs hp
  apply Ideal.span_le.mpr
  rintro q (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
  · obtain ⟨i', a, ha⟩ := h i
    change f (y i ^ 4) ∈ blocked z
    rw [map_pow, ha, mul_pow]
    exact Ideal.mul_mem_left _ _ (fourth z i')
  · obtain ⟨i', a, ha⟩ := h i
    obtain ⟨j', b, hb⟩ := h j
    change f (y i ^ 3 * y j ^ 3) ∈ blocked z
    rw [map_mul, map_pow, map_pow, ha, hb, mul_pow, mul_pow, mul_mul_mul_comm]
    exact Ideal.mul_mem_left _ _ (cubes z i' j')

/-- Only the common variable and uncombined coordinates count in
the new exponent bounds. Indeterminate coefficients are excluded. -/
def kept (J : Finset ι) (i : Option ι) : MvPolynomial (Option ι) R :=
  match i with
  | none => X none
  | some j => if j ∈ J then X none else X (some j)

theorem necessary (J : Finset ι) (p : MvPolynomial ι R)
    (h : p ∈ blocked X) : join J p ∈ blocked (kept J) := by
  refine send (join (R := R) J).toRingHom X (kept J) ?_ h
  intro i
  by_cases hi : i ∈ J
  · refine ⟨none, X (some i), ?_⟩
    simp [join, factor, kept, hi]
  · refine ⟨some i, 1, ?_⟩
    simp [join, factor, kept, hi]

#print axioms retract
#print axioms injective
#print axioms preserve
#print axioms send
#print axioms necessary
end AJT.Combine
