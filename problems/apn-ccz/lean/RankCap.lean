import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Subgroup.Basic

namespace APNRank

-- If every required label occurs, equal cardinality forces injectivity
-- even when the original normal map is ambient-valued.
theorem fiberInjection {P B E : Type*} [Fintype P] [Fintype B]
    (normal : P → E) (label : B → E) (distinct : Function.Injective label)
    (equalSize : Fintype.card B = Fintype.card P)
    (hits : ∀ b, ∃ p, normal p = label b) : Function.Injective normal := by
  classical
  choose w hw using hits
  have inj : Function.Injective w := fun {a b} h =>
    distinct ((hw a).symm.trans ((congrArg normal h).trans (hw b)))
  have onto := ((Fintype.bijective_iff_injective_and_card w).2 ⟨inj,equalSize⟩).2
  intro p q h
  obtain ⟨a,rfl⟩ := onto p
  obtain ⟨b,rfl⟩ := onto q
  exact congrArg w (distinct ((hw a).symm.trans (h.trans (hw b))))

-- Extend the normal by zero. A zero label also needs a unique representative,
-- already guaranteed if all nonzero labels have nonzero normals.
theorem rankCap {E L : Type*} [AddCommGroup E] [Fintype E]
    (P : AddSubgroup E) [Fintype P] (rot : E →+ E)
    (fixed : ∀ x, rot x = x → x = 0)
    (normal : E → L) (invariant : ∀ x, normal (rot x) = normal x)
    (dist : Function.Injective (fun p : P => normal p.val))
    {d n : ℕ} (sizeP : Fintype.card P = 2 ^ d) (sizeE : Fintype.card E = 2 ^ n) :
    d + d ≤ n := by
  have disj (x : E) (hx : x ∈ P) (hr : rot x ∈ P) : x = 0 := by
    have e := @dist ⟨rot x,hr⟩ ⟨x,hx⟩ (invariant x)
    exact fixed x (congrArg Subtype.val e)
  let f : P × P → E := fun z => z.1.val + rot z.2.val
  have inj : Function.Injective f := by
    rintro ⟨p,q⟩ ⟨u,v⟩ h
    change p.val + rot q.val = u.val + rot v.val at h
    have diff : rot (q.val - v.val) = u.val - p.val := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using h
    have hq := disj _ (P.sub_mem q.property v.property) (diff ▸ P.sub_mem u.property p.property)
    have eqv : q = v := Subtype.ext (sub_eq_zero.mp hq)
    subst v
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,sizeP,sizeE,← pow_add] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

#print axioms fiberInjection
#print axioms rankCap
end APNRank
