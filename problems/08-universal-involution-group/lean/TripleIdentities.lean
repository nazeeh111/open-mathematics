import OrbitPolarization

/-!
Three ordinary identities for a class-two triple. The proof is valid in
every admissible group and does not use the size of a local quotient.
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)

theorem two_elem {x y : A} (hx : square G.mul x = G.one) (hy : square G.mul y = G.one)
    (h : G.Commutes x y) : ∃ E, G.Elementary E ∧ E x ∧ E y := by
  refine ⟨G.Span (fun t => t = x ∨ t = y), G.elementary_span ?_ ?_,
    .atom (.inl rfl), .atom (.inr rfl)⟩
  · rintro _ (rfl | rfl) <;> assumption
  · rintro _ _ (rfl | rfl) (rfl | rfl) <;> first | rfl | exact h | exact h.symm

theorem four_elem {x y p q : A} (hx : square G.mul x = G.one) (hy : square G.mul y = G.one)
    (hp : square G.mul p = G.one) (hq : square G.mul q = G.one)
    (hxy : G.Commutes x y) (hxp : G.Commutes x p) (hxq : G.Commutes x q)
    (hyp : G.Commutes y p) (hyq : G.Commutes y q) (hpq : G.Commutes p q) :
    ∃ E, G.Elementary E ∧ E x ∧ E y ∧ E p ∧ E q := by
  refine ⟨G.Span (fun t => t = x ∨ t = y ∨ t = p ∨ t = q), G.elementary_span ?_ ?_,
    .atom (.inl rfl), .atom (.inr (.inl rfl)), .atom (.inr (.inr (.inl rfl))),
    .atom (.inr (.inr (.inr rfl)))⟩
  · rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      first | rfl | assumption | exact hxy.symm | exact hxp.symm | exact hxq.symm |
        exact hyp.symm | exact hyq.symm | exact hpq.symm

end UniversalInvolutionGroup.GroupLaws

namespace UniversalInvolutionGroup.Model

variable (M : Model k A)

theorem commute_pair_triple {x y z : A} (hx : square M.mul x = M.one)
    (hy : square M.mul y = M.one) (hz : square M.mul z = M.one)
    (h : M.groupLaws.Commutes x y) :
    M.groupLaws.Commutes (M.groupLaws.comm x (M.groupLaws.comm y z)) z := by
  let G := M.groupLaws
  obtain ⟨E, he, ex, ey⟩ := G.two_elem hx hy h
  have hb := M.elementary_orbit he hz
  have hs := G.orbit_self he z
  have ht : G.Orbit E z (G.comm y z) := by
    rw [M.sq_symm hy hz]
    exact G.orbit_shift he hb ey hs
  apply hb.comm _ hs
  rw [M.sq_symm hx (M.comm_square_mem hy hz)]
  exact G.orbit_shift he hb ex ht

theorem diagonal : M.groupLaws.Diagonal := by
  intro x e a hx he ha
  exact M.commute_pair_triple (M.comm_square_mem hx he) he ha (M.sq_comm_right hx he).symm

theorem triple_elem {y a c : A} (hy : square M.mul y = M.one)
    (ha : square M.mul a = M.one) (hc : square M.mul c = M.one)
    (hyc : M.groupLaws.Commutes y c) (hpc : M.groupLaws.Commutes (M.groupLaws.comm y a) c)
    (hqy : M.groupLaws.Commutes (M.groupLaws.comm a c) y) :
    ∃ E, M.groupLaws.Elementary E ∧ E y ∧ E c ∧ E (M.groupLaws.comm y a) ∧
      E (M.groupLaws.comm c a) := by
  rw [M.sq_symm ha hc] at hqy
  exact M.groupLaws.four_elem hy hc (M.comm_square_mem hy ha) (M.comm_square_mem hc ha)
    hyc (M.sq_comm_left hy ha) hqy.symm hpc.symm (M.sq_comm_left hc ha)
    (M.groupLaws.commutes_bracket hpc (M.sq_comm_right hy ha).symm)

/-- In left-normed notation the conclusions are YDADCA = YDACDA = 1
    and YDACA = YADCA. No hypothesis involves D other than its square. -/
theorem class_two_triple {y a c d : A} (hy : square M.mul y = M.one)
    (ha : square M.mul a = M.one) (hc : square M.mul c = M.one)
    (hd : square M.mul d = M.one)
    (hyc : M.groupLaws.Commutes y c) (hpc : M.groupLaws.Commutes (M.groupLaws.comm y a) c)
    (hqy : M.groupLaws.Commutes (M.groupLaws.comm a c) y) :
    let k := M.groupLaws.comm
    k (k (k (k (k y d) a) d) c) a = M.one ∧
    k (k (k (k (k y d) a) c) d) a = M.one ∧
    k (k (k (k y d) a) c) a = k (k (k (k y a) d) c) a := by
  let G := M.groupLaws
  obtain ⟨E, he, ey, ec, ep, eq⟩ := M.triple_elem hy ha hc hyc hpc hqy
  have hb := M.elementary_orbit he hd
  have hx := M.elementary_orbit hb ha
  have h := G.orbit_shift he hb ey (G.orbit_self he d)
  have shift : G.conj a c = G.mul a (G.comm c a) := by
    rw [G.comm_conj_right, M.sq_symm ha hc]
  have sw := G.orbit_vanish he hb hx ec eq shift (M.sq_comm_right hc ha) h
  have pol := G.polarize he hb ha ey ec ep eq rfl rfl M.diagonal
  dsimp only
  rw [M.sq_symm hy hd, M.sq_symm (M.comm_square_mem hy ha) hd]
  exact ⟨sw.1, sw.2.1, sw.2.2.trans pol⟩

end UniversalInvolutionGroup.Model
