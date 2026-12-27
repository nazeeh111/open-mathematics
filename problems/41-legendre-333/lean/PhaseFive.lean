import PhaseCycle

/-! Recovery of a third block from the rotation rates of the other five.
The known blocks on the second word are numbered zero and one. -/
namespace Legendre.Trip.Phase
open Finset Eis
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000

theorem twist_fixed : move 0 twist=twist := by
  ext j : 1
  have v : ∀ j : C, 10*j=0 ↔ j=0 := by decide
  simp only [move_at,twist,AddMonoidAlgebra.single_apply,neg_zero,
    show phase 0=1 by decide,one_mul,eq_comm (a:=(0:C)),v]

theorem twist_nonflat : ¬ Flat (proj twist) := by
  intro f
  have q := f 0 1
  simp only [proj_apply,twist,AddMonoidAlgebra.single_apply] at q
  exact (by decide : ¬project (if (0:C)=0 then (rho:I)^2 else 0)=
     project (if (0:C)=1 then (rho:I)^2 else 0)) q

theorem fixed_prod {x y : R} {i j : M}
    (hx : move i x = x) (hy : move j y = y) : move (i+j) (x*y) = x*y := by
  rw [move_mul,hx,hy]

theorem fixed_adj {x : R} {i : M} (hx : move i x=x) :
    move (-i) (adj x)=adj x := by
  rw [move_adj,hx]

theorem fixed_norm {x : R} {m : M} (h : Rate x m) : move 0 (powR x)=powR x := by
  have t := (fix_iff _ _).mpr h
  simpa only [powR,add_neg_cancel] using fixed_prod t (fixed_adj t)

theorem fixed_budget {a : SignWord} {i j k : M} (h : Rates a i j k) :
    move 0 (budget a) = budget a := by
  rw [budget,move_add,move_add,fixed_norm h.1,fixed_norm h.2.1,fixed_norm h.2.2]

theorem fixed_edges {a : SignWord} {r d : M} (h : Rates a r (r+d) (r-d)) :
    move d (edges a)=edges a := by
  have x := (fix_iff _ _).mpr (rate_prod h.1 h.2.1)
  have y := (fix_iff _ _).mpr (twist_rate (rate_prod h.2.1 h.2.2))
  have z := (fix_iff _ _).mpr (rate_prod h.2.2 h.1)
  have sub : ∀ r d : M, r-d-(r+d)=d := by decide
  rw [show r+d-r=d by ring] at x
  rw [sub] at y
  rw [show r-(r-d)=d by ring] at z
  rw [edges,move_add,move_add,x,y,z]

theorem fixed_pair {x y z : R} {e d : M} (hx : Rate x e) (hy : Rate y (e+d))
    (s : move d (adj x*y+twist*(adj y*z)+adj z*x) =
        adj x*y+twist*(adj y*z)+adj z*x)
    (p : move 0 (powR z) = powR z)
    (hn : x≠0 ∨ y≠0)
    (xs : Small x) (ys : Small y) (zs : Small z)
    (xq : normE (total x) ≤ 167) (yq : normE (total y) ≤ 167)
    (zq : normE (total z) ≤ 167) : Rate z (e-d) := by
  have a := (fix_iff _ _).mpr hx
  have b := (fix_iff _ _).mpr hy
  have c := (fix_iff _ _).mpr (rate_prod hx hy)
  rw [show e+d-e=d by ring] at c
  rw [move_add,move_add,c,add_assoc,add_assoc] at s
  have u := add_left_cancel s
  by_cases h : y=0
  · have xn := hn.resolve_right (not_not.mpr h)
    have ym : move d (adj z*x)=adj z*x := by
      have mz : move d 0=0 := by ext j : 1; simp
      simpa only [h,map_zero,zero_mul,mul_zero,mz,zero_add] using u
    have e1 := congrArg adj ym
    rw [← move_adj,map_mul,adj_adj,mul_comm z] at e1
    have e2 : ModFlat (move (-e+(e-d)) (adj x*z)) (adj x*z) := by
      rw [show -e+(e-d) = -d by ring,e1]
      unfold ModFlat
      rw [sub_self,map_zero]
      exact fun _ _ => rfl
    have ne : ¬ Flat (proj (adj x)) := by
      intro k
      have w := small_constant (adj_small xs) k (by simpa only [total_adj,sq_conj] using xq)
      exact xn (by simpa using congrArg adj w)
    exact from_flat zs zq (cancel_edge (fixed_adj a) ne e2)
  · have c1 := fixed_prod (fixed_prod (fixed_prod twist_fixed (fixed_adj b)) a) p
    have d1 : ∀ e d : M, 0 + (-(e+d)) + e + 0=d+d := by decide
    rw [d1] at c1
    have c2 : move d (twist*(adj y*z)) * move d (adj z*x) =
        twist*(adj y*z)*(adj z*x) := by
      rw [← move_mul,
        show twist*(adj y*z)*(adj z*x)=twist*adj y*x*powR z by unfold powR; ring,
        c1]
    have z1 := swapped u c2
    have z2 : ModFlat (move (0+d) (twist*(adj y*z))) (twist*(adj y*z)) := by
      simpa only [zero_add] using z1
    have z3 := cancel_edge twist_fixed twist_nonflat z2
    have ne : ¬ Flat (proj (adj y)) := by
      intro k
      have w := small_constant (adj_small ys) k (by simpa only [total_adj,sq_conj] using yq)
      exact h (by simpa using congrArg adj w)
    apply from_flat zs zq
    apply cancel_edge (fixed_adj b) ne
    have d2 : ∀ e d : M, -(e+d)+(e-d)=d := by decide
    simpa only [d2] using z3

theorem five {a b : SignWord} (h : IsPair a b) {c d e : M}
    (ha : Rates a c (c+d) (c-d))
    (hx : Rate (part b 0) e) (hy : Rate (part b 1) (e+d)) :
    Rate (part b (-1)) (e-d) := by
  have f := of_pair h
  have ed : move d (edges b)=edges b := by
    rw [show edges b= -edges a by rw [edges_neg f,neg_neg]]
    have mn (x : R) : move d (-x)= -move d x := by
      ext i : 1
      simp only [move_at,coeff_neg,mul_neg]
    rw [mn,fixed_edges ha]
  have r := congrArg (move 0) (full_budget f)
  have n : move 0 (167:R)=167 := by
    ext j : 1
    have v : ∀ j : C, 10*j=0 ↔ j=0 := by decide
    simp only [move_at,coeff_num,v,neg_zero,show phase 0=1 by decide,one_mul]
  rw [move_add,n,← full_budget f,fixed_budget ha] at r
  have t := add_left_cancel r
  rw [budget,move_add,move_add,fixed_norm hx,fixed_norm hy] at t
  have v : part b 0≠0 ∨ part b 1≠0 := by
    by_contra! hn
    have x : mass a ≤ 111 := by
      unfold mass
      linarith [en_le (word_ok f.1 0),en_le (word_ok f.1 1),en_le (word_ok f.1 (-1))]
    have y : mass b ≤ 37 := by
      rw [mass,hn.1,hn.2,show en 0=0 by simp [en,normE],zero_add,zero_add]
      exact en_le (word_ok f.2.1 _)
    linarith [mass_eq f]
  have w := total_eq f
  have an := total_nonneg a
  unfold totalMass at w an
  apply fixed_pair hx hy ed (add_left_cancel t) v (part_small f.2.1 _) (part_small f.2.1 _)
    (part_small f.2.1 _) <;>
    linarith [an,sq_nn (total (part b 0)),sq_nn (total (part b 1)),
      sq_nn (total (part b (-1)))]

end
end Legendre.Trip.Phase
