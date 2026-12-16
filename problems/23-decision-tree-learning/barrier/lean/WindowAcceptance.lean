import Direct.Sharp

/-!
Independent consumer for the uniform quadratic separation.
Only ordinary finite sets, Boolean strings and counts appear in the
statement. Its graph parts have one completion for every free string.
-/

open Finset
open scoped Classical
namespace CheckWindows

def Statement (k : ℕ) : Prop :=
  let q := 1024*k
  let w := 1002*q+1
  let D := q*k
  ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I),
    Fintype.card I = q^2+w ∧
    ∃ (f : (I → Bool) → Bool) (J : Type) (_ : Fintype J)
      (S : J → Finset I) (v : J → I → Bool),
    (∀ j, (S j).card ≤ w) ∧
    (∀ x : I → Bool, ∀ i j, (∀ p ∈ S i, x p = v i p) →
      (∀ p ∈ S j, x p = v j p) → i = j) ∧
    (∀ x, f x = true ↔ ∃ j, ∀ p ∈ S j, x p = v j p) ∧
    (univ.filter (fun x => f x = true)).card * 2 = Fintype.card (I → Bool) ∧
    2^(500*k) * (univ.filter fun x : I → Bool =>
      ∃ T : Finset I, T.card < D ∧ ∀ y : I → Bool,
        (∀ i ∈ T, y i = x i) → f y = false).card ≤ Fintype.card (I → Bool) ∧
    ∀ (H : Type) [Fintype H] (leaf : (I → Bool) → H)
      (pivots : H → Finset I) (label : H → Bool),
      (∀ h, ∀ x : I → Bool, ∃! y : I → Bool,
        leaf y = h ∧ ∀ i ∉ pivots h, y i = x i) →
      2^(1152*k) * (univ.filter (fun x => label (leaf x) ≠ f x)).card ≤
        Fintype.card (I → Bool) →
      2^(128*k) * Fintype.card (I → Bool) ≤ 2^(128*k) *
        (2*(univ.filter fun x => D ≤ (pivots (leaf x)).card).card)
        + 6 * Fintype.card (I → Bool) ∧
      2^D ≤ 4 * Fintype.card H

open Direct.Windows

theorem accepted (k : ℕ) (pos : 0 < k) : Statement k := by
  obtain ⟨I,de,fi,size,P,c,half,zeros,lower,form⟩ := separation k pos
  let F := fun x => decide (P x)
  refine ⟨I,de,fi,size,F,↥(records c),inferInstance,
    (fun j => j.val.1),(fun j => j.val.2),form.1,form.2.1,form.2.2,?_,?_,?_⟩
  · have one : (fun x => F x = true) = P := by funext x; simp [F]
    rw [← mass_eq _,one]
    exact half
  · unfold Rare at zeros
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) zeros
    intro x hx
    obtain ⟨_,T,b,red⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _,T,b,?_⟩
    intro y eq
    exact of_decide_eq_false (red y eq)
  intro H inst leaf pivots label complete err
  have g : ∀ h, Direct.Graphs.Graph (Direct.Graphs.part leaf h) (pivots h) := by
    intro h x
    simpa [Direct.Graphs.part] using complete h x
  have e : Rare (wrong P leaf label) (1152*k) := by
    unfold Rare wrong
    rw [mass_eq _]
    exact err
  have out := lower H leaf pivots label g e
  unfold large at out
  rw [mass_eq _] at out
  exact out

#print axioms accepted
#print axioms Direct.Windows.spill
#print axioms Direct.Windows.robust
#print axioms Direct.Windows.balance_switch
#print axioms Direct.Windows.graph_thickness
#print axioms Direct.Windows.change
#print axioms Direct.Windows.separation

end CheckWindows
