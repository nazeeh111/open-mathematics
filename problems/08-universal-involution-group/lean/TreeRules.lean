import OrbitTail

/-!
Local normalization of square-one commutator trees. The atoms in this
file are actual elements of the universal group, equipped with proofs
that they square to the identity.
-/

namespace UniversalInvolutionGroup.ColourDescent

abbrev M := canonical 4

structure Atom where
  val : G4
  sq : square mul val = one

namespace Atom

def e : Atom := ⟨one, M.oneMul M.one⟩
def mark (i : Mark) : Atom := ⟨gen i, M.genSq i⟩
def k (x y : Atom) : Atom := ⟨U.comm x.val y.val, M.comm_square_mem x.sq y.sq⟩

local infixl:65 " ⋆ " => k

theorem ext {x y : Atom} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

theorem zero_iff {x y : Atom} : x ⋆ y = e ↔ U.Commutes x.val y.val :=
  ⟨fun h => U.comm_eq_one_iff.mp (congrArg val h), fun h => ext (U.comm_eq_one_iff.mpr h)⟩

theorem sym (x y : Atom) : x ⋆ y = y ⋆ x := ext (M.sq_symm x.sq y.sq)

theorem zero_sym {x y : Atom} (h : x ⋆ y = e) : y ⋆ x = e := (sym y x).trans h

theorem zero_l (y : Atom) : e ⋆ y = e := ext (U.comm_one_left _)

theorem zero_r (y : Atom) : y ⋆ e = e := ext (U.comm_one_right _)

theorem self (x : Atom) : x ⋆ x = e := zero_iff.mpr rfl

theorem rep_l (x y : Atom) : x ⋆ y ⋆ x = e :=
  zero_iff.mpr (M.sq_comm_left x.sq y.sq).symm

theorem rep_r (x y : Atom) : x ⋆ y ⋆ y = e :=
  zero_iff.mpr (M.sq_comm_right x.sq y.sq).symm

theorem both {x y z : Atom} (h : x ⋆ z = e) (g : y ⋆ z = e) : x ⋆ y ⋆ z = e :=
  zero_iff.mpr (U.commutes_bracket (zero_iff.mp h).symm (zero_iff.mp g).symm).symm

theorem rotate (x y z : Atom) (h : x ⋆ z = e) : x ⋆ y ⋆ z = z ⋆ y ⋆ x :=
  ext (M.rotate x.sq y.sq z.sq (zero_iff.mp h))

theorem tail (x y z : Atom) (h : y ⋆ z = e) : x ⋆ y ⋆ z = x ⋆ z ⋆ y := by
  rw [sym x y, rotate y x z h, sym z x]

theorem transfer (x y z : Atom) (h : x ⋆ z = e) : x ⋆ y ⋆ z = x ⋆ (y ⋆ z) := by
  rw [rotate x y z h, sym z y, sym (y ⋆ z) x]

theorem nest (x y z : Atom) : (x ⋆ y) ⋆ (x ⋆ z) = x ⋆ y ⋆ z ⋆ x := by
  rw [sym x z, ← transfer (x ⋆ y) z x (rep_l x y)]

/-- Commuting endpoints allow the other two commutators to be taken
    in a common elementary abelian orbit. -/
theorem fork (x y d : Atom) (h : x ⋆ y = e) : (x ⋆ d) ⋆ (y ⋆ d) = e := by
  obtain ⟨E, he, ex, ey⟩ := U.two_elem x.sq y.sq (zero_iff.mp h)
  have hb := M.elementary_orbit he d.sq
  have hd := U.orbit_self he d.val
  rw [sym x d, sym y d]
  exact zero_iff.mpr (hb.comm (U.orbit_shift he hb ex hd) (U.orbit_shift he hb ey hd))

theorem mid (x y d : Atom) (h : x ⋆ y = e) : x ⋆ d ⋆ y ⋆ d = e := by
  rw [transfer (x ⋆ d) y d (rep_r x d)]
  exact fork x y d h

theorem top_pair (x y z : Atom) : x ⋆ y ⋆ z ⋆ x ⋆ y = e := by
  rw [← nest, rotate (x ⋆ y) (x ⋆ z) y (rep_r x y), sym y (x ⋆ z)]
  exact fork (x ⋆ z) x y (rep_l x z)

theorem top_outer (x y z : Atom) : x ⋆ y ⋆ z ⋆ x ⋆ z = e := by
  rw [← nest, sym (x ⋆ y) (x ⋆ z), nest]
  exact top_pair x z y

theorem top_inner (x y z : Atom) : x ⋆ y ⋆ z ⋆ x ⋆ x = e := rep_r _ _

theorem triple_pair (x y z : Atom) : (x ⋆ y ⋆ z) ⋆ (x ⋆ z ⋆ y) = e := by
  have h : (x ⋆ y ⋆ z) ⋆ (x ⋆ z) = e := fork (x ⋆ y) x z (rep_l x y)
  rw [sym (x ⋆ z) y, ← transfer (x ⋆ y ⋆ z) y (x ⋆ z) h]
  have hx : x ⋆ y ⋆ z ⋆ y ⋆ x = e := by rw [sym x y]; exact top_pair y x z
  have hz : x ⋆ y ⋆ z ⋆ y ⋆ z = e := by rw [sym x y]; exact top_outer y x z
  exact zero_sym (both (zero_sym hx) (zero_sym hz))

/-- The three noncommuting edges may form a path. Polarize the shared
    input over the square-one product of the two commuting marks x,z. -/
theorem path (x y z d : Atom) (hxy : x ⋆ y = e) (hxz : x ⋆ z = e)
    (hyd : y ⋆ d = e) : (x ⋆ d) ⋆ (y ⋆ z) = e := by
  have sq : square U.mul (U.mul x.val z.val) = U.one := by
    rw [U.square_mul_of_commutes (zero_iff.mp hxz), show square U.mul x.val = U.one from x.sq,
      show square U.mul z.val = U.one from z.sq, U.oneMul]
  let t : Atom := ⟨U.mul x.val z.val, sq⟩
  have after := zero_iff.mp (fork d y t (zero_sym hyd))
  have start := zero_iff.mp (fork d y z (zero_sym hyd))
  have c : U.Commutes (U.comm (U.mul x.val z.val) d.val)
      (U.comm (U.mul x.val z.val) y.val) := by
    rw [← M.sq_symm d.sq t.sq, ← M.sq_symm y.sq t.sq]
    exact after
  rw [U.comm_mul_left, U.comm_mul_left, U.comm_eq_one_iff.mpr (zero_iff.mp hxy),
    U.conj_one, U.oneMul, M.sq_symm z.sq y.sq] at c
  have h : U.Commutes (U.comm y.val z.val) (U.comm z.val d.val) := by
    rw [M.sq_symm z.sq d.sq]
    exact start.symm
  have g := U.commutes_mul c.symm (U.commutes_inv h)
  rw [U.assoc, U.mulInv, U.mulOne] at g
  have fixed := U.commutes_conj g z.val
  rw [U.conjugate_fixed (M.sq_comm_right y.sq z.sq).symm, U.conj_comp,
    show U.mul z.val z.val = U.one from z.sq,
    U.conjugate_fixed ((U.mulOne _).trans (U.oneMul _).symm)] at fixed
  exact zero_iff.mpr fixed.symm

theorem path_left (x y z d : Atom) (hxy : x ⋆ y = e) (hxz : x ⋆ z = e)
    (hyd : y ⋆ d = e) : x ⋆ d ⋆ z ⋆ y = e := by
  rw [transfer (x ⋆ d) z y (both hxy (zero_sym hyd)), sym z y]
  exact path x y z d hxy hxz hyd

theorem path_middle (x y z d : Atom) (hxy : x ⋆ y = e) (hxz : x ⋆ z = e)
    (hyd : y ⋆ d = e) : z ⋆ d ⋆ x ⋆ y = e := by
  rw [rotate z d x (zero_sym hxz)]
  exact path_left x y z d hxy hxz hyd

end Atom
end UniversalInvolutionGroup.ColourDescent
