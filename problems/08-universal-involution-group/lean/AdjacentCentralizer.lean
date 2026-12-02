import Residual

namespace UniversalInvolutionGroup

namespace GroupLaws

variable (G : GroupLaws A)

theorem comm_eq_mul_conj_of_square_one {x g : A}
    (hx : square G.mul x = G.one) :
    G.comm x g = G.mul x (G.conj x g) := by
  unfold comm conj
  rw [G.inverse_unique hx]

theorem commutes_comm {x y z : A} (hxy : G.Commutes x y) (hxz : G.Commutes x z) :
    G.Commutes x (G.comm y z) :=
  G.commutes_mul (G.commutes_inv hxy) (G.commutes_mul (G.commutes_inv hxz)
    (G.commutes_mul hxy hxz))

end GroupLaws

/-- Commutators with a shared square-one input commute when the other
inputs are commuting square-one elements. -/
theorem Model.commutators_commute_of_commuting_square_one (M : Model n A)
    {d e f : A} (hd : square M.mul d = M.one)
    (he : square M.mul e = M.one) (hf : square M.mul f = M.one)
    (hef : M.groupLaws.Commutes e f) :
    M.groupLaws.Commutes (M.groupLaws.comm d e) (M.groupLaws.comm d f) := by
  let G := M.groupLaws
  change G.Commutes (G.comm d e) (G.comm d f)
  have hde := M.commutes_self_conj_of_square_one hd he
  have hdf := M.commutes_self_conj_of_square_one hd hf
  have hconj := M.conjugates_commute_of_commuting_square_one hd he hf hef
  rw [G.comm_eq_mul_conj_of_square_one hd, G.comm_eq_mul_conj_of_square_one hd]
  exact G.commutes_mul ((G.commutes_mul rfl hde).symm)
    ((G.commutes_mul hdf.symm hconj.symm).symm)

/-- In the adjacent configuration, the commutator with the common commuting
mark centralizes both other d-commutators, their mutual commutator,
and the d-commutator of the two other marks' commutator. -/
theorem Model.adjacent_commutator_centralizer (M : Model n A)
    {t x z d : A} (ht : square M.mul t = M.one)
    (hx : square M.mul x = M.one) (hz : square M.mul z = M.one)
    (hd : square M.mul d = M.one)
    (htx : M.groupLaws.Commutes t x) (htz : M.groupLaws.Commutes t z) :
    let G := M.groupLaws
    let p := G.comm d t
    let u := G.comm d x
    let v := G.comm d z
    G.Commutes p u ∧ G.Commutes p v ∧ G.Commutes p (G.comm u v) ∧
      G.Commutes p (G.comm d (G.comm x z)) := by
  dsimp
  have hu := M.commutators_commute_of_commuting_square_one hd ht hx htx
  have hv := M.commutators_commute_of_commuting_square_one hd ht hz htz
  have hsq : square M.mul (M.groupLaws.comm x z) = M.one := by
    have hf := M.groupLaws.fourth_product_eq_comm_square hx hz
    exact hf.symm.trans (M.pair x z hx hz)
  have htq := M.groupLaws.commutes_comm htx htz
  have hq := M.commutators_commute_of_commuting_square_one hd ht hsq htq
  exact ⟨hu, hv, M.groupLaws.commutes_comm hu hv, hq⟩

end UniversalInvolutionGroup

namespace UniversalInvolutionGroup

/-- The additive and bracket identities used by the characteristic-two
Jacobi calculation. Only the zero laws and the required Jacobi form enter. -/
structure CharacteristicTwoBracket (A : Type u) where
  zero : A
  add : A → A → A
  bracket : A → A → A
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  bracket_zero : ∀ x, bracket x zero = zero
  bracket_add : ∀ x y z, bracket x (add y z) = add (bracket x y) (bracket x z)
  symmetric : ∀ x y, bracket x y = bracket y x
  jacobi : ∀ x y z,
    bracket x (bracket y z) = add (bracket (bracket x y) z) (bracket y (bracket x z))

namespace CharacteristicTwoBracket

variable (L : CharacteristicTwoBracket A)

local infixl:65 " + " => L.add
local notation "⁅" x ", " y "⁆" => L.bracket x y

/-- With the indicated commuting bracket, Jacobi rotates the last
input of the left-normed bracket into the inner bracket. -/
theorem rotation {u z d : A} (hud : ⁅u, d⁆ = L.zero) :
    ⁅⁅u, z⁆, d⁆ = ⁅u, ⁅z, d⁆⁆ := by
  calc
    ⁅⁅u, z⁆, d⁆ = ⁅d, ⁅u, z⁆⁆ := L.symmetric _ _
    _ = ⁅⁅d, u⁆, z⁆ + ⁅u, ⁅d, z⁆⁆ := L.jacobi _ _ _
    _ = ⁅u, ⁅z, d⁆⁆ := by
      rw [L.symmetric d u, hud, L.symmetric L.zero z, L.bracket_zero,
        L.zero_add, L.symmetric d z]

/-- The graded calculation for the bracket of t with the two d-commutators.
The three premises involving p are the shared-input row identities. -/
theorem adjacent_jacobi {t x z d : A}
    (htx : ⁅t, x⁆ = L.zero) (htz : ⁅t, z⁆ = L.zero)
    (hpu : ⁅⁅t, d⁆, ⁅x, d⁆⁆ = L.zero)
    (hpv : ⁅⁅t, d⁆, ⁅z, d⁆⁆ = L.zero)
    (hpw : ⁅⁅t, d⁆, ⁅⁅x, z⁆, d⁆⁆ = L.zero) :
    ⁅t, ⁅⁅x, d⁆, ⁅z, d⁆⁆⁆ = L.zero := by
  let p := ⁅t, d⁆
  let u := ⁅x, d⁆
  let v := ⁅z, d⁆
  have htu : ⁅t, u⁆ = ⁅x, p⁆ := by
    change ⁅t, ⁅x, d⁆⁆ = _
    rw [L.jacobi, htx, L.symmetric L.zero d, L.bracket_zero, L.zero_add]
  have htv : ⁅t, v⁆ = ⁅z, p⁆ := by
    change ⁅t, ⁅z, d⁆⁆ = _
    rw [L.jacobi, htz, L.symmetric L.zero d, L.bracket_zero, L.zero_add]
  have hl : ⁅⁅x, p⁆, v⁆ = ⁅p, ⁅x, v⁆⁆ := by
    have hv : ⁅p, v⁆ = L.zero := hpv
    rw [L.jacobi p x v, L.symmetric p x, hv, L.bracket_zero, L.add_zero]
  have hr : ⁅u, ⁅z, p⁆⁆ = ⁅p, ⁅u, z⁆⁆ := by
    have hu : ⁅p, u⁆ = L.zero := hpu
    calc
      ⁅u, ⁅z, p⁆⁆ = ⁅u, ⁅p, z⁆⁆ := congrArg (L.bracket u) (L.symmetric z p)
      _ = ⁅p, ⁅u, z⁆⁆ := by
        rw [L.jacobi p u z, hu, L.symmetric L.zero z, L.bracket_zero, L.zero_add]
  have hw : ⁅x, v⁆ + ⁅u, z⁆ = ⁅⁅x, z⁆, d⁆ := by
    calc
      ⁅x, v⁆ + ⁅u, z⁆ = ⁅d, ⁅x, z⁆⁆ := by
        rw [L.jacobi d x z, L.symmetric d x, L.symmetric d z]
        exact L.add_comm _ _
      _ = ⁅⁅x, z⁆, d⁆ := L.symmetric _ _
  change ⁅t, ⁅u, v⁆⁆ = _
  calc
    ⁅t, ⁅u, v⁆⁆ = ⁅p, ⁅x, v⁆⁆ + ⁅p, ⁅u, z⁆⁆ := by rw [L.jacobi t u v, htu, htv, hl, hr]
    _ = ⁅p, ⁅x, v⁆ + ⁅u, z⁆⁆ := by
      exact (L.bracket_add _ _ _).symm
    _ = L.zero := by rw [hw]; exact hpw

/-- The same conclusion with the unrotated left-normed word. -/
theorem adjacent_left_normed_jacobi {t x z d : A}
    (htx : ⁅t, x⁆ = L.zero) (htz : ⁅t, z⁆ = L.zero)
    (hud : ⁅⁅x, d⁆, d⁆ = L.zero)
    (hpu : ⁅⁅t, d⁆, ⁅x, d⁆⁆ = L.zero)
    (hpv : ⁅⁅t, d⁆, ⁅z, d⁆⁆ = L.zero)
    (hpw : ⁅⁅t, d⁆, ⁅⁅x, z⁆, d⁆⁆ = L.zero) :
    ⁅t, ⁅⁅⁅x, d⁆, z⁆, d⁆⁆ = L.zero := by
  rw [L.rotation hud]
  exact L.adjacent_jacobi htx htz hpu hpv hpw

end CharacteristicTwoBracket
end UniversalInvolutionGroup
