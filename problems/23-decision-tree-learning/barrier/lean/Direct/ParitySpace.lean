import Direct.ParityBias

/-! Use binary linear maps as the finite index sets for the union bounds.
Rank deficiency supplies a map into the kernel by selecting basis vectors. -/

open Finset Direct.Coding
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity

variable {m n d t h N J : ℕ}

def pad (_u : t ≤ d) : Hom t d where
  toFun x := fun j => if hj : j.val < t then x ⟨j.val,hj⟩ else 0
  map_add' x y := by
    funext j
    by_cases e : j.val < t <;> simp [e]
  map_smul' c x := by
    funext j
    by_cases e : j.val < t <;> simp [e]

theorem pad_injective (u : t ≤ d) : Function.Injective (pad u) := by
  intro x y e
  funext i
  simpa [pad,i.isLt] using congrFun e (Fin.castLE u i)

theorem subword (A : Hom d n) (u : t ≤ Module.finrank Bit (LinearMap.ker A)) :
    ∃ V : Hom t d, Function.Injective V ∧ ∀ x, A (V x) = 0 := by
  let e := (Module.finBasis Bit (LinearMap.ker A)).equivFun.symm
  let g := (LinearMap.ker A).subtype.comp (e.toLinearMap.comp (pad u))
  refine ⟨g,?_,fun x => (e (pad u x)).property⟩
  exact Subtype.val_injective.comp (e.injective.comp (pad_injective u))

theorem words_card (m : ℕ) : Fintype.card (Word m) = 2^m := by
  simp [Word,Bit,Fintype.card_fun,ZMod.card]

def homFin (m n : ℕ) : Fintype (Hom m n) := Fintype.ofInjective
  (fun f : Hom m n => (fun x => f x)) (fun _ _ e => LinearMap.ext (fun x => congrFun e x))

theorem maps_card (m n : ℕ) [Fintype (Hom m n)] :
    Fintype.card (Hom m n) = 2^(m*n) := by
  rw [Module.card_eq_pow_finrank (K := Bit)]
  rw [Module.finrank_linearMap Bit Bit]
  simp [Word,Bit,Module.finrank_pi,ZMod.card]

theorem narrow {A : Hom d n} (bad : 2*Module.finrank Bit (LinearMap.range A) < d) :
    ∃ V : Hom ((d+1)/2) d, Function.Injective V ∧ ∀ x, A (V x) = 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker A
  have eq : Module.finrank Bit (Word d) = d := by simp [Word,Module.finrank_pi]
  rw [eq] at h
  exact subword A (by omega)

abbrev Block (N J h : ℕ) := Fin (8*h) → Draw N (512*J)

def measure (z : Block N J h) : Hom N (8*h) :=
  LinearMap.pi (fun i => sample (z i))

def silent (U : Hom t N) (J h : ℕ) :=
  univ.filter fun z : Block N J h => ∀ x, measure z (U x) = 0

theorem silent_card (U : Hom t N) (J h : ℕ) :
    (silent U J h).card ≤ (blind U (512*J)).card^(8*h) := by
  let enc := fun z : ↥(silent U J h) => fun i : Fin (8*h) =>
    (⟨z.val i,mem_filter.mpr ⟨mem_univ _,fun x =>
      congrFun ((mem_filter.mp z.property).2 x) i⟩⟩ : ↥(blind U (512*J)))
  have inject : Function.Injective enc := by
    intro x y e
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective enc inject

theorem square {P M : ℕ} (pos : 0 < t) (bound : (4*2^t) * P ≤ 5*M) :
    2^t * P^2 ≤ M^2 := by
  have h := Nat.pow_le_pow_left bound 2
  rw [mul_pow,mul_pow,mul_pow] at h
  have large : 2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  have e : 5^2 * 2^t ≤ 4^2 * (2^t)^2 := by
    rw [pow_two (2^t),← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (5:ℕ)^2 by decide)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ e).trans h

theorem silence (U : Hom t N) (dist : Distant U) (pos : 0 < t) (cap : t ≤ J) (h : ℕ) :
    2^(t*(4*h)) * (silent U J h).card ≤ Fintype.card (Block N J h) := by
  refine (Nat.mul_le_mul_left _ (silent_card _ _ _)).trans ?_
  have b := Nat.pow_le_pow_left (square pos (single U dist pos cap)) (4*h)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,show 2*(4*h)=8*h by ring] at b
  rw [Fintype.card_fun,Fintype.card_fin]
  exact b

end Direct.Parity
