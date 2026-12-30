import Direct.GroupsBound
import Direct.GroupsSearch
import Direct.GroupsRepair

open Finset Direct.Groups
open scoped Classical
noncomputable section
namespace CheckGroups

variable {I A : Type} {r : ℕ} {f : Finset I → Prop}

theorem rectangle_bound (r : ℕ) (big : 2 ≤ r) :
    ∃ (J : Type) (_ : Fintype J) (v : Finset J → Prop),
      Fintype.card J = ((r+2)/2)*((r+3)/2) ∧ Monotone v ∧
      ¬Product r v ∧ ∀ i b, Product r (pin v i b) :=
  Direct.Groups.lower big

theorem pinning (p : Product r f) (fixed z : Finset I) :
    Product r (fun x => f ((x \ fixed) ∪ (z ∩ fixed))) :=
  p.restrict fixed z

theorem meet {fixed ctrl : Finset I} (z : Finset I) (h : Controls r f ctrl)
    (m : ¬ Product r (sectionOf f fixed z)) :
    ∃ i ∈ ctrl, i ∉ fixed :=
  meets_failure h m

theorem recognition [Fintype I] (r k : ℕ) (v : Finset I → Prop) :
    (search r v k ∅).Nonempty ↔
      ∃ c : Finset I, c.card ≤ k ∧ ∀ z, Product r (sectionOf v c z) :=
  Direct.Groups.found_iff r k v

variable [DecidableEq I] {u : I → A} {g : A → Finset I → Prop}
    {p B X : Finset I} {j : I}

theorem repair_owner (sf : Split r u g f) (yes : f p) (m : j ∈ X)
    (win : f ((p \ B) ∪ X))
    (fail : ¬ f ((p \ B) ∪ X.erase j)) :
    ∃ i ∈ B, u i = u j :=
  sf.repair yes m win fail

theorem capacity (sf : Split r u g f) (yes : f p)
    (need : ∀ i ∈ p, ¬ f (p.erase i)) (S : Finset I) (sub : S ⊆ p)
    (a : A) (same : ∀ i ∈ S, u i = a) :
    S.card ≤ r :=
  sf.count yes need S sub a same

theorem change_owner (sf : Split r u g f) {x : Finset I} {i a : I} (yes : f p)
    (no : ¬ f x) (first : f (insert i x))
    (every : ∀ b ∈ X, f (insert b x))
    (lost : ¬ f (p.erase a)) (again : f (p.erase a ∪ X)) :
    u a = u i :=
  sf.replace yes no first every lost again

end CheckGroups

#print axioms CheckGroups.rectangle_bound
#print axioms CheckGroups.pinning
#print axioms CheckGroups.meet
#print axioms CheckGroups.recognition
#print axioms CheckGroups.repair_owner
#print axioms CheckGroups.capacity
#print axioms CheckGroups.change_owner
