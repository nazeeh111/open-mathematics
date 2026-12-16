import Direct.Joint

/-!
The only inputs are the scale and its numerical range. A term in the
CNF block is the falsifying pattern of one clause. There are no
disjointness or multiplicity hypotheses whatsoever on those patterns.
-/

open Finset
open scoped Classical
namespace CheckJoint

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
    (∀ (H : Type) [Fintype H] (T : H → Finset I) (b : H → I → Bool),
      2^q * (univ.filter (fun x => ¬(f x = true ↔ ¬ ∃ j, ∀ p ∈ T j, x p = b j p))).card ≤
        Fintype.card (I → Bool) →
      16 * (univ.filter (fun x : I → Bool => ∃ j, (T j).card < D ∧
        ∀ p ∈ T j, x p = b j p)).card ≤ Fintype.card (I → Bool) ∧
      Fintype.card (I → Bool) ≤ 4 * (univ.filter (fun x : I → Bool => ∃ j, D ≤ (T j).card ∧
        ∀ p ∈ T j, x p = b j p)).card ∧
      2^D ≤ 4 * Fintype.card H) ∧
    ∀ (H : Type) [Fintype H] (leaf : (I → Bool) → H)
      (pivots : H → Finset I) (label : H → Bool),
      (∀ h, ∀ x : I → Bool, ∃! y : I → Bool,
        leaf y = h ∧ ∀ i ∉ pivots h, y i = x i) →
      2^q * (univ.filter (fun x => label (leaf x) ≠ f x)).card ≤
        Fintype.card (I → Bool) →
      2^k * Fintype.card (I → Bool) ≤ 2^k *
        (2*(univ.filter fun x => D ≤ (pivots (leaf x)).card).card)
        + 6 * Fintype.card (I → Bool) ∧
      2^D ≤ 4 * Fintype.card H

open Direct.Windows

theorem accepted (k : ℕ) (big : 20 ≤ k) : Statement k := by
  obtain ⟨I,de,fi,size,P,c,form,half,_,cnf,lower⟩ := joint k big
  let F := fun x => decide (P x)
  refine ⟨I,de,fi,size,F,↥(records c),inferInstance,
    (fun j => j.val.1),(fun j => j.val.2),form.1,form.2.1,form.2.2,?_,?_,?_⟩
  · have one : (fun x => F x = true) = P := by funext x; simp [F]
    rw [← mass_eq _,one]
    exact half
  · intro H inst T b err
    have e : Rare (disagreement P T b) (1024*k) := by
      unfold Rare
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) err
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have ne := (mem_filter.mp hx).2
      simpa only [F,decide_eq_true_eq] using ne
    obtain ⟨small,heavy,bound⟩ := cnf H T b e
    unfold Rare shortClause at small
    unfold longClause at heavy
    unfold UniformBarrier.Agrees at small heavy
    rw [mass_eq _] at small heavy
    exact ⟨small,heavy,bound⟩
  intro H inst leaf pivots label complete err
  have g : ∀ h, Direct.Graphs.Graph (Direct.Graphs.part leaf h) (pivots h) := by
    intro h x
    simpa [Direct.Graphs.part] using complete h x
  have e : Rare (wrong P leaf label) (1024*k) := by
    unfold Rare wrong
    rw [mass_eq _]
    exact err
  have out := lower H leaf pivots label g e
  unfold large at out
  rw [mass_eq _] at out
  exact out

#print axioms accepted
#print axioms Direct.Windows.clause_thickness
#print axioms Direct.Windows.Forcing.sheltered_rare
#print axioms Direct.Windows.spare_row
#print axioms Direct.Windows.joint

end CheckJoint
