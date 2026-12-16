import Barrier.Cube
import Mathlib.Data.ZMod.Basic

/-!
Local certificates for unsatisfiable 3-CNFs restricted to a linear image.
The code coordinates and the variables in the formula can be different.
-/

open Finset
open scoped BigOperators

namespace Direct

abbrev Bit := ZMod 2

section Compress
variable {C Y U : Type} [Fintype C] [Fintype U]


/-- A covering family of functions represented by at most |U| features
has a covering subfamily of at most |U| functions. -/
theorem compress (loss : C → Y → Bit) (weight : C → U → Bit)
    (feature : U → Y → Bit)
    (expand : ∀ c y, loss c y = ∑ i, weight c i * feature i y)
    (bad : ∀ y, ∃ c, loss c y ≠ 0) :
    ∃ S : Finset C, S.card ≤ Fintype.card U ∧ ∀ y, ∃ c ∈ S, loss c y ≠ 0 := by
  classical
  let covers := fun S : Finset C => ∀ y, ∃ c ∈ S, loss c y ≠ 0
  let pool := univ.powerset.filter covers
  have full : (univ : Finset C) ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fun y => by simpa using bad y⟩
  obtain ⟨S, hs, minimal⟩ := exists_min_image pool card ⟨_,full⟩
  have hit := (mem_filter.mp hs).2
  refine ⟨S, ?_, hit⟩
  have privateHit : ∀ c : S, ∃ y, loss c y ≠ 0 ∧ ∀ d : S, d ≠ c → loss d y = 0 := by
    intro c
    have failed : ¬ covers (S.erase c.val) := fun h => not_le.mpr (card_erase_lt_of_mem c.property) (minimal _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩))
    unfold covers at failed
    push_neg at failed
    obtain ⟨y, hy⟩ := failed
    obtain ⟨d, hd, hd'⟩ := hit y
    have eq : d = c.val := Classical.byContradiction fun h => hd' (hy d (mem_erase.mpr ⟨h,hd⟩))
    exact ⟨y, eq ▸ hd', fun i ne => hy _ (mem_erase.mpr ⟨ne ∘ Subtype.ext, i.property⟩)⟩
  let store := fun (a : S → Bit) (i : U) => ∑ c, a c * weight c i
  have evaluate : ∀ (a : S → Bit) (y : Y), (∑ i, store a i * feature i y) = ∑ c : S, a c * loss c y := by
    intro a y
    simp only [store, expand, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have inj : Function.Injective store := by
    intro a b eq
    funext c
    obtain ⟨y, hy, rest⟩ := privateHit c
    have read : ∀ z : S → Bit, ∑ i, store z i * feature i y = z c := by
      intro z
      rw [evaluate, sum_eq_single_of_mem c (mem_univ c)]
      · rw [(show ∀ u : Bit, u ≠ 0 → u = 1 by decide) _ hy, mul_one]
      intro d _ ne
      rw [rest d ne, mul_zero]
    exact (read a).symm.trans ((congrArg (fun v : U → Bit => ∑ i, v i * feature i y) eq).trans (read b))
  have size := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun, Fintype.card_coe, Bit, ZMod.card] at size
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp size

end Compress

/-- A literal specifies a variable and the bit that satisfies it.
Short nonempty clauses can repeat a literal. -/
abbrev Lit (V : Type) := V × Bit
abbrev Clause (V : Type) := Lit V × Lit V × Lit V

variable {V J : Type}

def Sat (c : Clause V) (x : V → Bit) : Prop :=
  x c.1.1 = c.1.2 ∨ x c.2.1.1 = c.2.1.2 ∨ x c.2.2.1 = c.2.2.2

def loss (c : Clause V) (x : V → Bit) : Bit :=
  (x c.1.1 - c.1.2) * (x c.2.1.1 - c.2.1.2) * (x c.2.2.1 - c.2.2.2)


theorem loss_ne (c : Clause V) (x : V → Bit) : loss c x ≠ 0 ↔ ¬ Sat c x := by
  unfold loss Sat
  exact (show ∀ a b d e f g : Bit, (a - b) * (d - e) * (f - g) ≠ 0 ↔ ¬(a = b ∨ d = e ∨ f = g) by decide) _ _ _ _ _ _

variable [Fintype J]

def forms (L : V → J → Bit) (y : J → Bit) (v : V) : Bit :=
  ∑ j, L v j * y j

def weight (L : V → J → Bit) (v : Lit V) : Option J → Bit
  | none => -v.2
  | some j => L v.1 j

def coord (y : J → Bit) : Option J → Bit
  | none => 1
  | some j => y j

abbrev Triple (J : Type) := Option J × Option J × Option J

def coeff (L : V → J → Bit) (c : Clause V) (i : Triple J) : Bit :=
  weight L c.1 i.1 * weight L c.2.1 i.2.1 * weight L c.2.2 i.2.2

def monomial (i : Triple J) (y : J → Bit) : Bit :=
  coord y i.1 * coord y i.2.1 * coord y i.2.2

theorem eval_lit (L : V → J → Bit) (v : Lit V) (y : J → Bit) :
    forms L y v.1 - v.2 = ∑ j, weight L v j * coord y j := by
  simp [forms, Fintype.sum_option, weight, coord, sub_eq_add_neg, add_comm]

theorem eval_clause (L : V → J → Bit) (c : Clause V) (y : J → Bit) :
    loss c (forms L y) = ∑ i, coeff L c i * monomial i y := by
  unfold loss
  rw [eval_lit L c.1, eval_lit L c.2.1, eval_lit L c.2.2]
  rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Triple, Fintype.sum_prod_type, Finset.mul_sum, coeff, monomial]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
  ac_rfl

/-- Select at most (J+1)^3 *input* clauses. Every possible
choice of center bits violates at least one of the selected clauses. -/
theorem basis_clauses {C : Type} [Fintype C] (cs : C → Clause V)
    (L : V → J → Bit) (unsat : ¬ ∃ y, ∀ c, Sat (cs c) (forms L y)) :
    ∃ S : Finset C, S.card ≤ (Fintype.card J + 1)^3 ∧
      ∀ y, ∃ c ∈ S, ¬ Sat (cs c) (forms L y) := by
  classical
  push_neg at unsat
  have h : ∀ y, ∃ c, loss (cs c) (forms L y) ≠ 0 := by
    intro y
    obtain ⟨c,hc⟩ := unsat y
    exact ⟨c,(loss_ne _ _).mpr hc⟩
  obtain ⟨S,small,bad⟩ := compress (fun c y => loss (cs c) (forms L y)) (fun c => coeff L (cs c)) monomial (fun c => eval_clause L (cs c)) h
  refine ⟨S, ?_, ?_⟩
  · simpa [Triple, Fintype.card_option, Fintype.card_prod, pow_succ, mul_assoc] using small
  intro y
  obtain ⟨c,mem,hc⟩ := bad y
  exact ⟨c,mem,(loss_ne _ _).mp hc⟩

end Direct
