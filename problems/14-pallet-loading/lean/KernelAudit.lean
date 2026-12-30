import KernelLength
import KernelExamples

/-! Independent applications of the reduction and word certificate.
Coordinates are real, each orientation is chosen independently, and
closed boundaries may meet. The model and the numeric budgets are
expanded at this interface. -/

namespace PalletLoading.Waste.Audit

def placed (W H a b n : ℕ) : Prop :=
  ∃ w h : Fin n → ℤ, (∀ i, (w i = a ∧ h i = b) ∨ (w i = b ∧ h i = a)) ∧
  ∃ x y : Fin n → ℝ,
    (∀ i, (0:ℝ)≤x i ∧ (0:ℝ)≤y i ∧ x i+w i≤(W:ℝ) ∧ y i+h i≤(H:ℝ)) ∧
    (∀ i j, i≠j → x i+w i≤x j ∨ x j+w j≤x i ∨ y i+h i≤y j ∨ y j+h j≤y i)

theorem model (W H a b n : ℕ) : placed W H a b n ↔ RealPacks W H a b n := by
  simp only [placed,RealPacks,Fits,Int.cast_zero,Int.cast_natCast]

def allowed (A B a b n : ℕ) :=
  let g := a.gcd b
  max 1 ((A/g)*(B/g)-n*((a/g)*(b/g)))

theorem cost (A B a b n : ℕ) : parameter A B a b n=allowed A B a b n := by
  unfold parameter slack normal allowed
  dsimp only
  rcases le_total (a/a.gcd b) (b/a.gcd b) with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,mul_comm (b/a.gcd b)]

theorem decision (A B a b n : ℕ) (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    let K := allowed A B a b n
    let Q := (kernel A B a b n).board
    0<Q.W ∧ 0<Q.H ∧ 0<Q.a ∧ Q.a≤Q.b ∧ 0<Q.n ∧
    Q.W≤900*(6*K)^4 ∧ Q.H≤900*(6*K)^4 ∧ Q.n≤900*(6*K)^4 ∧ Q.b≤6*K ∧
    (placed A B a b n ↔ placed Q.W Q.H Q.a Q.b Q.n) := by
  simpa only [model,cost] using kernel_spec (A:=A) (B:=B) ha hb hn

theorem certificate (A B a b n : ℕ) (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    let K := allowed A B a b n
    placed A B a b n ↔ ∃ code : List Bool,
      code.length≤2*(900*(6*K)^4+K) ∧ verify A B a b n code=true := by
  simpa only [model,cost] using verify_iff (A:=A) (B:=B) ha hb hn

theorem sound (A B a b n : ℕ) (ha : 0<a) (hb : 0<b) (hn : 0<n)
    (code : List Bool) (h : verify A B a b n code=true) : placed A B a b n :=
  (model _ _ _ _ _).mpr (verify_sound ha hb hn h)

theorem binary (A B a b n : ℕ) (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    let K := allowed A B a b n
    let Q := (kernel A B a b n).board
    let bits := 21+4*(K.log2+1)
    Q.W<2^bits ∧ Q.H<2^bits ∧ Q.a<2^bits ∧ Q.b<2^bits ∧ Q.n<2^bits := by
  rw [← cost]
  exact kernel_bits ha hb hn

example : placed 20101 20302 100 101 40405 := (model _ _ _ _ _).mpr
  ((Two.opening _).mpr le_rfl)

example : ¬placed 20101 20302 100 101 40406 := fun h =>
  absurd ((Two.opening _).mp ((model _ _ _ _ _).mp h)) (by decide)

example : parse [true,true]=none ∧ parse [false]=none := by decide

#print axioms model
#print axioms decision
#print axioms certificate
#print axioms sound
#print axioms binary
#print axioms polynomial_waste
#print axioms Two.opening
end PalletLoading.Waste.Audit
