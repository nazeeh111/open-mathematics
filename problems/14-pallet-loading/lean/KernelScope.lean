import KernelLength
import KernelExamples

/-! Independent interface for the exact original count. The orientation
choice is encoded directly by a Boolean function on the tile indices. -/

namespace KernelReferee
open PalletLoading PalletLoading.Waste

def side (a b : ℕ) (r : Bool) : ℤ := if r then (a:ℤ) else (b:ℤ)
def Packing (A B a b n : ℕ) : Prop :=
  ∃ o : Fin n → Bool, ∃ x y : Fin n → ℝ,
    (∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + side a b (o i) ≤ A ∧ y i + side b a (o i) ≤ B) ∧
    (∀ i j, i ≠ j →
      x i + side a b (o i) ≤ x j ∨ x j + side a b (o j) ≤ x i ∨
      y i + side b a (o i) ≤ y j ∨ y j + side b a (o j) ≤ y i)

theorem model (A B a b n : ℕ) : Packing A B a b n ↔ RealPacks A B a b n := by
  constructor
  · rintro ⟨o,x,y,h⟩
    refine ⟨fun i => side a b (o i),fun i => side b a (o i),?_,x,y,?_⟩
    · intro i
      cases e : o i <;> simp [side,e]
    · simpa only [Fits,Int.cast_zero,Int.cast_natCast] using h
  · rintro ⟨w,h,shape,x,y,fit⟩
    let o (i : Fin n) := decide (w i = (a:ℤ))
    have sides (i : Fin n) : w i=side a b (o i) ∧ h i=side b a (o i) := by
      have dim := shape i
      simp only [side,o,decide_eq_true_eq]
      split <;> omega
    refine ⟨o,x,y,?_⟩
    have ew : w=(fun i => side a b (o i)) := funext fun i => (sides i).1
    have eh : h=(fun i => side b a (o i)) := funext fun i => (sides i).2
    rw [ew,eh] at fit
    simpa only [Fits,Int.cast_zero,Int.cast_natCast] using fit

theorem exact (A B a b n : ℕ) (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    let g := a.gcd b
    let K := max 1 ((A/g)*(B/g)-n*((a/g)*(b/g)))
    let Q := (kernel A B a b n).board
    (Packing A B a b n ↔ Packing Q.W Q.H Q.a Q.b Q.n) ∧
    (Packing A B a b n ↔ ∃ code : List Bool,
        code.length ≤ 2*(900*(6*K)^4+K) ∧ verify A B a b n code = true) := by
  have e : parameter A B a b n=max 1 ((A/a.gcd b)*(B/a.gcd b)-n*((a/a.gcd b)*(b/a.gcd b))) := by
    simp only [parameter,slack,normal]
    rcases le_total (a/a.gcd b) (b/a.gcd b) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [max_eq_left h,min_eq_right h,mul_comm (b/a.gcd b)]
  have z := kernel_spec (A:=A) (B:=B) ha hb hn
  dsimp only
  simp only [model,←e]
  exact ⟨z.2.2.2.2.2.2.2.2.2,verify_iff ha hb hn⟩

theorem parsed (c : List Bool) (w : List Word.Letter) (yes : parse c=some w) :
    c.length = 2*w.length := by
  cases c with
  | nil =>
    simp only [parse, Option.some.injEq] at yes
    rw [←yes]
    rfl
  | cons x tail =>
    cases tail with
    | nil => cases x <;> simp [parse] at yes
    | cons y rest =>
      cases h : parse rest with
      | none => cases x <;> cases y <;> simp [parse,h] at yes
      | some v =>
        have e := parsed rest v h
        cases x <;> cases y <;> simp [parse,h] at yes <;>
          subst w <;> simp only [List.length_cons] <;> omega
termination_by c.length

theorem exact_length {A B a b n : ℕ} {Q : Board} {c : List Bool}
    (search : kernel A B a b n = .search Q) (yes : verify A B a b n c=true) :
    c.length=2*(Q.n+parameter A B a b n) := by
  cases h : parse c with
  | none => simp [verify,h] at yes
  | some w =>
    simp only [verify,h,search,Outcome.read,Word.check,Bool.and_eq_true,decide_eq_true_eq] at yes
    rw [parsed c w h,yes.1.2.2.2]

#eval [kernel 5 5 1 3 8 == .search ⟨5,5,1,3,8⟩,
       kernel 1 1 3 3 1 == .no,
       kernel 4 3 3 2 2 == .yes,
       kernel 3 3 2 3 1 == .search ⟨3,3,2,3,1⟩,
       !verify 5 5 1 3 8 [],
       verify 4 3 3 2 2 [],
       !verify 4 3 3 2 2 [true,true],
       !verify 4 3 3 2 2 [false]]

#print axioms model
#print axioms exact
#print axioms parsed
#print axioms exact_length
#check PalletLoading.Waste.correct
#check PalletLoading.Waste.kernel_spec
#check PalletLoading.Waste.verify_sound
#check PalletLoading.Waste.verify_iff
#check PalletLoading.Waste.kernel_bits
#check PalletLoading.Waste.polynomial_waste
end KernelReferee
