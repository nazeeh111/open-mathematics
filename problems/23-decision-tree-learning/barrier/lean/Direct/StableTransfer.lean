import Direct.StableLocal
import Direct.Access

/-! Adaptive simulation, restriction and individual influence loss for rare modifications. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes Direct.Primes.Depth
open scoped Classical
noncomputable section
namespace Direct.Stability
set_option maxHeartbeats 1900000

variable {I J A : Type}

/-- Each query either has a public answer or needs one source label
and a known possible complement. -/
inductive Route (I : Type)
  | publicBit : Bool → Route I
  | project : Input I → Bool → Route I

def askOnce (f : Fn I) : Route I → Bool
  | .publicBit b => b
  | .project x flip => f x ^^ flip

def redirect (r : Input J → Route I) : Program J A → Program I A
  | .stop h => .stop h
  | .ask x go =>
    match r x with
    | .publicBit b => redirect r (go b)
    | .project y flip => .ask y (fun z => redirect r (go (z ^^ flip)))

theorem answers (r : Input J → Route I) (p : Program J A) (f : Fn I) :
    (redirect r p).run f = p.run (fun x => askOnce f (r x)) := by
  induction p with
  | stop => rfl
  | ask x go ih =>
    rw [redirect,Program.run]
    cases r x <;> simp only [askOnce,Program.run,ih]

theorem redirect_cost (r : Input J → Route I) (p : Program J A) :
    (redirect r p).cost ≤ p.cost := by
  induction p with
  | stop => exact le_rfl
  | ask x go ih =>
    have l := ih false
    have h := ih true
    rw [redirect,Program.cost]
    cases r x with
    | publicBit b => cases b <;> simp only <;> omega
    | project y flip =>
      cases flip <;> simp [Program.cost] <;> omega

variable [DecidableEq I] [Fintype I]

theorem ham_card (f g : Fn I) :
    ham f g = (univ.filter fun x => f x ≠ g x).card := by
  rw [ham,card_filter]
  refine sum_congr rfl ?_
  intro x _
  by_cases e : f x = g x <;> simp [e]

theorem freeze (S : Finset I) (v : Input I) (f g : Fn I) :
    ham (pin S v f) (pin S v g) ≤ ham f g * 2^S.card := by
  let E := fun x => f x ≠ g x
  let B := univ.filter E
  let C := univ.filter fun x => pin S v f x ≠ pin S v g x
  have sends : ∀ x ∈ C, overwrite S x (fun i => v i) ∈ B := by
    intro x hx
    have same : overwrite S x (fun i => v i) = fixBits S v x := by
      funext i
      by_cases h : i ∈ S <;> simp [overwrite,fixBits,h]
    rw [same]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  rw [ham_card,ham_card]
  exact refill_bound C B S v sends

/-- Only the coordinates from the reference parity have to be charged. -/
theorem loss (P : Finset I) (f g : Fn I) :
    weight P g ≤ mass f + 2*P.card*ham f g := by
  calc
    _ ≤ ∑ j ∈ P, (edges f j + 2*ham g f) := sum_le_sum fun j _ => move g f j
    _ = weight P f + 2*P.card*ham f g := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,swap g f]
      unfold weight
      ring
    _ ≤ _ := Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ P)) _

end Direct.Stability
