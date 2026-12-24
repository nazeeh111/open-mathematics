import TripParity

/-! From monomiality to the obstruction on Eisenstein words. -/
namespace Legendre.Trip
open Finset Eis
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 1600000

def Atom (a : R) : Prop := ∃ k : C, ∃ u : I, normE u = 1 ∧ a = single k u

theorem unit_sign {z : I} (h : normE z=1) :
    (conjugate z)^2=z ∨ (conjugate z)^2= -z := by
  have r := re_bound z (le_of_eq h)
  have t : 3*z.im^2 ≤ 4 := by linarith [four_sq z,sq_nonneg (2*z.re-z.im)]
  have a : z.re= -1 ∨ z.re=0 ∨ z.re=1 := by omega
  have b : z.im= -1 ∨ z.im=0 ∨ z.im=1 := by
    have u : z.im ≤ 1 := by
      by_contra v
      have : 2 ≤ z.im := by omega
      nlinarith
    have v : -1 ≤ z.im := by
      by_contra l
      have : z.im ≤ -2 := by omega
      nlinarith
    omega
  rcases z with ⟨x,y⟩
  dsimp only at a b
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    first | left; decide | right; decide | norm_num [normE] at h

theorem atom_sqrt {g : R} (h : Atom g) : ∃ r : R, Atom r ∧ (r^2=g ∨ r^2= -g) := by
  obtain ⟨k,u,p,rfl⟩ := h
  let i : C := 19*k
  have it : i+i=k := by
    dsimp [i]
    rw [← add_mul,show (19:C)+19=1 by decide,one_mul]
  refine ⟨single i (conjugate u), ⟨i,conjugate u,by rw [sq_conj,p],rfl⟩,?_⟩
  rw [AddMonoidAlgebra.single_pow, two_smul,it]
  rcases unit_sign p with a|a
  · left; rw [a]
  · right
    ext j : 1
    rw [coeff_neg,a,AddMonoidAlgebra.single_apply,AddMonoidAlgebra.single_apply]
    split <;> simp

theorem atom_pow {g : R} (h : Atom g) : powR g = 1 := by
  obtain ⟨k,u,p,rfl⟩ := h
  have a : u*conjugate u = 1 := by
    apply Eis.ext
    · exact (sq_re u).trans p
    · simp; ring
  rw [powR,adj_single,AddMonoidAlgebra.single_mul_single,add_neg_cancel,a,
    AddMonoidAlgebra.one_def]

theorem atom_letters {g x : R} (h : Atom g) (hx : Allowed x) : Allowed (g*x) := by
  obtain ⟨k,u,p,rfl⟩ := h
  intro i
  rw [AddMonoidAlgebra.single_mul_apply]
  rcases hx (-k+i) with z|z
  · left; rw [z,mul_zero]
  · right; rw [sq_mul,p,z,one_mul]

theorem atom_product {g : R} (h : Atom g) (x : R) : powR (g*x) = powR x := by
  calc
    _ = powR g*powR x := by simp only [powR,map_mul]; ring
    _ = _ := by rw [atom_pow h,one_mul]

theorem atom_energy {g : R} (h : Atom g) (x : R) : en (g*x)=en x := by
  rw [← pow_coeff,← pow_coeff x,atom_product h]

theorem unit_forms {W Z g : R} (h : Atom g) (a : adj (W+Z)=g*(W-Z)) :
    powR W+powR Z=g*(W^2-Z^2) := by
  have b := congrArg adj a
  change adj (adj (W+Z))=adj (g*(W-Z)) at b
  rw [adj_adj,map_mul] at b
  have c : g*(W+Z)=adj (W-Z) := by
    rw [b,← mul_assoc,show g*adj g=1 from atom_pow h,one_mul]
  rw [map_add] at a
  rw [map_sub] at c
  apply nat_cancel 2 (by decide)
  change 2*(powR W+powR Z)=2*(g*(W^2-Z^2))
  unfold powR
  linear_combination (W+Z)*a - (W-Z)*c

theorem no_channels {W Z U V : R} (hw : Allowed W) (hz : Allowed Z)
    (hu : Allowed U) (hv : Allowed V)
    (b : powR W+powR Z+2*(powR U+powR V)=167)
    (r : adj (W+Z)*U + (W-Z)*adj V = 0) : False := by
  obtain ⟨g,hg,ax,az⟩ := offdiag hw hz hu hv b r
  have ha : Atom g := one_site hg
  have low : 19 ≤ en W + en Z := by
    have := sign_en b
    have x := en_le hu
    have y := en_le hv
    omega
  have eq : powR V=powR U := by
    rw [← atom_product ha U,← az,pow_neg,pow_adj]
  rw [unit_forms ha ax,eq] at b
  obtain ⟨n,hn,p|p⟩ := atom_sqrt ha
  · apply power_obstruction (atom_letters hn hw) (atom_letters hn hz)
      (by rw [atom_energy hn,atom_energy hn]; exact low) (powR U)
    rw [mul_pow,mul_pow,p]
    linear_combination b
  · apply power_obstruction (atom_letters hn hz) (atom_letters hn hw)
      (by rw [atom_energy hn,atom_energy hn,add_comm]; exact low) (powR U)
    rw [mul_pow,mul_pow,p]
    linear_combination b

end
end Legendre.Trip
