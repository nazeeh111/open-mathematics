import TreeRules

/-!
All four-input guards needed in the selected hypercentral proof slice.
The graph descriptions refer to known commuting pairs. These arguments
do not require a coset enumeration or an order calculation.
-/

namespace UniversalInvolutionGroup.ColourDescent.Atom

local infixl:65 " ⋆ " => k

theorem star (x y z d : Atom) (hxy : x ⋆ y = e) (hxz : x ⋆ z = e)
    (hyz : y ⋆ z = e) :
    x ⋆ d ⋆ y ⋆ z ⋆ d = e ∧ (x ⋆ d ⋆ y) ⋆ (z ⋆ d) = e := by
  obtain ⟨E, he, ex, ey, ez, _⟩ := U.four_elem x.sq y.sq z.sq z.sq
    (zero_iff.mp hxy) (zero_iff.mp hxz) (zero_iff.mp hxz) (zero_iff.mp hyz)
    (zero_iff.mp hyz) rfl
  have hb := M.elementary_orbit he d.sq
  have hd := U.orbit_self he d.val
  have h := U.orbit_shift he hb ey (U.orbit_shift he hb ex hd)
  rw [sym x d, sym z d]
  exact ⟨zero_iff.mpr (hb.comm (U.orbit_shift he hb ez h) hd),
    zero_iff.mpr (hb.comm h (U.orbit_shift he hb ez hd))⟩

theorem adjacent_e (u x y d : Atom) (hux : u ⋆ x = e) (huy : u ⋆ y = e) :
    (x ⋆ d ⋆ u) ⋆ (y ⋆ d ⋆ x) = e := by
  rw [rotate x d u (zero_sym hux)]
  exact fork (u ⋆ d) (y ⋆ d) x (fork u y d huy)

theorem adjacent_a (u x y d : Atom) (hux : u ⋆ x = e) (huy : u ⋆ y = e) :
    u ⋆ d ⋆ x ⋆ y ⋆ d ⋆ x = e := by
  rw [rotate (u ⋆ d ⋆ x) y d (mid u x d hux), sym d y,
    tail (y ⋆ d) (u ⋆ d ⋆ x) x (rep_r (u ⋆ d) x)]
  exact zero_sym (fork (u ⋆ d) (y ⋆ d) x (fork u y d huy))

theorem adjacent_b (u x y d : Atom) (hux : u ⋆ x = e) (huy : u ⋆ y = e) :
    x ⋆ d ⋆ y ⋆ u ⋆ d ⋆ u = e := by
  let v := u ⋆ d ⋆ x
  have vu : v ⋆ u = e := both (rep_l u d) (zero_sym hux)
  have vd : v ⋆ d = e := mid u x d hux
  rw [tail (x ⋆ d) y u (zero_sym huy), rotate x d u (zero_sym hux)]
  change v ⋆ y ⋆ d ⋆ u = e
  rw [transfer (v ⋆ y) d u (both vu (zero_sym huy)), sym d u, transfer v y (u ⋆ d) (rep_l _ _),
    sym y (u ⋆ d)]
  exact zero_sym (path_left u v y d (zero_sym vu) huy vd)

theorem adjacent_c (u x y d : Atom) (hux : u ⋆ x = e) (huy : u ⋆ y = e) :
    (x ⋆ d ⋆ y ⋆ d) ⋆ (u ⋆ d) = e := by
  rw [tail (x ⋆ d ⋆ y) d (u ⋆ d) (zero_sym (rep_r u d)),
    rotate (x ⋆ d) y (u ⋆ d) (fork x u d (zero_sym hux))]
  exact both (mid u y d huy) (rep_r x d)

theorem adjacent_d (u x y d : Atom) (hux : u ⋆ x = e) (huy : u ⋆ y = e) :
    (u ⋆ d ⋆ x) ⋆ (x ⋆ d ⋆ y) = e := by
  rw [rotate u d x hux, sym (x ⋆ d) u, sym (x ⋆ d) y]
  exact fork u y (x ⋆ d) huy

theorem matching_a (a b c d : Atom) (hab : a ⋆ b = e) (hcd : c ⋆ d = e) :
    a ⋆ c ⋆ b ⋆ d ⋆ b ⋆ a = e := by
  have h : (a ⋆ c) ⋆ (a ⋆ d) = e := by
    rw [sym a c, sym a d]
    exact fork c d a hcd
  rw [tail (a ⋆ c ⋆ b ⋆ d) b a (zero_sym hab),
    rotate (a ⋆ c ⋆ b) d a (both (rep_l a c) (zero_sym hab)),
    sym (a ⋆ d) (a ⋆ c ⋆ b)]
  exact mid (a ⋆ c) (a ⋆ d) b h

theorem matching_b (a b c d : Atom) (hab : a ⋆ b = e) (hcd : c ⋆ d = e) :
    (a ⋆ c) ⋆ (b ⋆ d) ⋆ a ⋆ d = e := by
  let v := a ⋆ d ⋆ b
  have va : v ⋆ a = e := both (rep_l a d) (zero_sym hab)
  have vd : v ⋆ d = e := mid a b d hab
  rw [transfer (a ⋆ c) (b ⋆ d) a (rep_l a c), rotate b d a (zero_sym hab)]
  change (a ⋆ c) ⋆ v ⋆ d = e
  rw [tail (a ⋆ c) v d vd, sym a c]
  exact path_middle d v c a (zero_sym vd) (zero_sym hcd) va

theorem class_two (y a c d : Atom) (hyc : y ⋆ c = e) (hpc : y ⋆ a ⋆ c = e)
    (hqy : a ⋆ c ⋆ y = e) :
    y ⋆ d ⋆ a ⋆ d ⋆ c ⋆ a = e ∧
    y ⋆ d ⋆ a ⋆ c ⋆ d ⋆ a = e ∧
    y ⋆ d ⋆ a ⋆ c ⋆ a = y ⋆ a ⋆ d ⋆ c ⋆ a := by
  have h := M.class_two_triple y.sq a.sq c.sq d.sq
    (zero_iff.mp hyc) (zero_iff.mp hpc) (zero_iff.mp hqy)
  exact ⟨ext h.1, ext h.2.1, ext h.2.2⟩

/-- The original B₂ tail 01203203102. -/
theorem special_tail (a b c d : Atom) :
    a ⋆ b ⋆ c ⋆ a ⋆ d ⋆ c ⋆ a ⋆ d ⋆ b ⋆ a ⋆ c = e := by
  let y := a ⋆ b ⋆ c
  have hyc : y ⋆ c = e := rep_r _ _
  have hpc : y ⋆ a ⋆ c = e := mid (a ⋆ b) a c (rep_l a b)
  have hqy : (a ⋆ c) ⋆ y = e := fork a (a ⋆ b) c (zero_sym (rep_l a b))
  let t := y ⋆ a ⋆ d ⋆ c ⋆ a ⋆ d
  have h := M.triple_tail y.sq a.sq c.sq d.sq
    (zero_iff.mp hyc) (zero_iff.mp hpc) (zero_iff.mp hqy)
  have ta : t ⋆ a = e := zero_iff.mpr h.1
  have tc : t ⋆ c = e := zero_iff.mpr h.2.1
  have ty : t ⋆ y = e := zero_iff.mpr h.2.2
  change t ⋆ b ⋆ a ⋆ c = e
  rw [rotate t b a ta, tail (a ⋆ b) t c tc]
  exact zero_sym ty

end UniversalInvolutionGroup.ColourDescent.Atom
