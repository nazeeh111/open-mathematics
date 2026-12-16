import Direct.Graphs
import Direct.Rare

/-!
Pointwise pinning up to a single ambient exceptional set implies a
lower bound on the mass of large-codimension graph parts. The pivot
functions are arbitrary and may vary with the part.
-/

open Finset UniformBarrier Direct.Graphs
open scoped Classical
noncomputable section
namespace Direct.Windows

variable {I Q : Type} [DecidableEq I] [Fintype I] [Fintype Q]
variable {T D : ℕ}

def Covered (f bad : Input I → Prop) (T D : ℕ) :=
  ∀ S : Finset I, S.card < D → ∃ R : Finset I,
    R.card ≤ T ∧ (∀ i ∈ R, i ∉ S) ∧ ∀ x : Input I, Agrees R x (fun _ => true) → f x ∨ bad x

def wrong (f : Input I → Prop) (q : Input I → Q) (a : Q → Bool) (x : Input I) :=
  a (q x) ≠ decide (f x)

def smallZero (fixed : Q → Finset I) (a : Q → Bool) (i : Q) :=
  (fixed i).card < D ∧ a i = false

def large (q : Input I → Q) (fixed : Q → Finset I) (x : Input I) :=
  D ≤ (fixed (q x)).card

theorem little {f bad : Input I → Prop} (forced : Covered f bad T D)
    (q : Input I → Q) (fixed : Q → Finset I) (a : Q → Bool)
    (gr : ∀ i, Graph (part q i) (fixed i)) :
    mass (fun x => smallZero (D := D) fixed a (q x)) ≤
      (mass (wrong f q a) + mass bad)*2^T := by
  have h := aggregate_error q fixed gr (wrong f q a) bad (smallZero (D := D) fixed a)
    (U := T)
  have pin : ∀ i, smallZero (D := D) fixed a i →
      ∃ R : Finset I, R.card ≤ T ∧ (∀ j ∈ R, j ∉ fixed i) ∧
      ∃ p, ∀ x ∈ part q i, Agrees R x p → wrong f q a x ∨ bad x := by
    rintro i ⟨small,zero⟩
    obtain ⟨R,sz,free,force⟩ := forced (fixed i) small
    refine ⟨R,sz,free,fun _ => true,?_⟩
    intro x hx agree
    rcases force x agree with one|exception
    · left
      have e := (mem_filter.mp hx).2
      simp [wrong,e,zero,one]
    exact Or.inr exception
  exact h pin

omit [Fintype Q] in
theorem split_zero (f : Input I → Prop) (q : Input I → Q) (fixed : Q → Finset I)
    (a : Q → Bool) :
    mass (fun x => ¬ f x) ≤ mass (large (D := D) q fixed) +
       (mass (fun x => smallZero (D := D) fixed a (q x)) + mass (wrong f q a)) := by
  refine le_trans ?_ ((plus_mass (large (D := D) q fixed) _).trans (Nat.add_le_add_left
    (plus_mass (fun x => smallZero (D := D) fixed a (q x)) (wrong f q a)) _))
  apply lower_mass
  intro x zero
  by_cases deep : D ≤ (fixed (q x)).card
  · exact Or.inl deep
  right
  by_cases lab : a (q x) = false
  · exact Or.inl ⟨lt_of_not_ge deep,lab⟩
  exact Or.inr (by simp [wrong,zero,lab])

theorem graph_thickness {f bad : Input I → Prop} {r : ℕ} (d : 0 < D) (gap : 4 ≤ r)
    (balanced : mass f * 2 = Fintype.card (Input I))
    (forced : Covered f bad T D) (tiny : Rare bad (T+r))
    (q : Input I → Q) (fixed : Q → Finset I) (a : Q → Bool)
    (gr : ∀ i, Graph (part q i) (fixed i)) (err : Rare (wrong f q a) (T+r)) :
    2^r * Fintype.card (Input I) ≤
      2^r * (2*mass (large (D := D) q fixed)) + 6 * Fintype.card (Input I) ∧
    2^D ≤ 4 * Fintype.card Q := by
  let N := Fintype.card (Input I)
  let H := mass (large (D := D) q fixed)
  let Z := mass (fun x => smallZero (D := D) fixed a (q x))
  let E := mass (wrong f q a)
  have recov : 2^r * Z ≤ 2*N := by
    have bound := Nat.mul_le_mul_left (2^r) (little forced q fixed a gr)
    have sum := Nat.add_le_add err tiny
    rw [← mul_add,pow_add] at sum
    refine bound.trans (le_trans (le_of_eq ?_) (sum.trans_eq (two_mul N).symm))
    ac_rfl
  have narrow : 2^r * E ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_left r T))).trans err
  have base : N ≤ 2*(H + (Z+E)) := by
    have val := split_zero (D := D) f q fixed a
    have total := split_mass f
    unfold N H Z E
    omega
  have main : 2^r * N ≤ 2^r * (2*H) + 6*N := by
    linarith only [Nat.mul_le_mul_left (2^r) base,recov,narrow]
  refine ⟨main,?_⟩
  have quarter : N ≤ 4 * H := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^r by positivity)
    have enough := Nat.mul_le_mul_right N
      (show 16 ≤ 2^r from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) gap)
    linarith only [enough, main, Nat.zero_le N]
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
  have low : H * 2^(e+1) ≤ Fintype.card Q * N := by
    unfold H large
    rw [mass_eq _]
    exact deep_mass q fixed gr e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N from Fintype.card_pos)
  calc
    _ ≤ 2^(e+1) * (4 * H) := Nat.mul_le_mul_left _ quarter
    _ = 4 * (H * 2^(e+1)) := by ac_rfl
    _ ≤ 4 * (Fintype.card Q * N) := Nat.mul_le_mul_left 4 low
    _ = _ := (mul_assoc _ _ _).symm

end Direct.Windows
