import AxisBoundary

/-! A parity obstruction for normalized Legendre pairs with two symmetric masks. -/
namespace Legendre.Axis
open Finset Binary
noncomputable section
set_option maxHeartbeats 1500000

theorem sign_row {a : Word} (sign : ∀ i, a i=1 ∨ a i= -1) (r : R) :
    project Nine.π a r = 37-2*pc a r := by
  rw [projection,pc,projection]
  have q : (∑ j : J, a (site r j)) = ∑ j : J, (1-2*neg a (site r j)) :=
    sum_congr rfl fun j _ => bit_rep sign _
  rw [q,sum_sub_distrib,←mul_sum]
  simp [ZMod.card]

theorem support_lag {a b : Word} (h : IsPair a b) {s : R} (hs : s ≠ 0) :
    corr (pc a) s + corr (pc b) s = 6105 := by
  have pairs := (pair_iff_counts h.1 h.2.1 h.2.2.1).mp h
  unfold pc
  rw [project_corr,project_corr,← proj_add,projection]
  have eq : ∀ j : J, corr (neg a) (site s j)+corr (neg b) (site s j)=165 := by
    intro j
    exact pairs _ (fun e => hs ((Trip.loc_zero _ _).mp e).1)
  simp [eq,ZMod.card]

theorem row_relation {a b : Word} (h : IsPair a b)
    (d : Shape (mask a b)) (e : Shape (revMask a b))
    (s k : R) (hs : s ≠ 0) (hk : k+k=s) :
    (project Nine.π a s+project Nine.π a (-s)-2*project Nine.π a k)%8=4 := by
  have c := boundary h d e
  have count : ∑ i, pc a i = 166 := (project_sum _ _).trans (neg_sum (fun i => (h.1 i).1) h.2.1)
  have rel := half_relation (pc a) (pc b) (fun i => (c i).1) (fun i => (c i).2.1)
    (fun i => (c i).2.2) count s k hs hk (support_lag h hs)
  simp only [sign_row (fun i => (h.1 i).1)]
  omega

def obstruction (x : R → ℤ) : Prop :=
  (x 3-x 6)%8=4 ∧ (x 1+x 4+x 7-(x 2+x 5+x 8))%8=4

theorem axes_one {a b : Word} (h : IsPair a b)
    (d : Shape (mask a b)) (e : Shape (revMask a b)) :
    obstruction (project Nine.π a) := by
  have h1 := row_relation h d e 1 5 (by decide) (by decide)
  have h4 := row_relation h d e 4 2 (by decide) (by decide)
  have h7 := row_relation h d e 7 8 (by decide) (by decide)
  have h3 := row_relation h d e 3 6 (by decide) (by decide)
  rw [show -(1:R)=8 by decide] at h1
  rw [show -(4:R)=5 by decide] at h4
  rw [show -(7:R)=2 by decide] at h7
  rw [show -(3:R)=6 by decide] at h3
  unfold obstruction
  omega

theorem axes_both {a b : Word} (h : IsPair a b)
    (d : Shape (mask a b)) (e : Shape (revMask a b)) :
    obstruction (project Nine.π a) ∧ obstruction (project Nine.π b) := by
  have h' : IsPair b a :=
    ⟨fun i => (h.1 i).symm,h.2.2.1,h.2.1,fun s hs => by rw [add_comm]; exact h.2.2.2 s hs⟩
  have swap : mask b a = mask a b := funext fun _ => add_comm _ _
  exact ⟨axes_one h d e,axes_one h' (swap.symm ▸ d) ((swap_axis e).symm ▸ e)⟩

end
end Legendre.Axis
