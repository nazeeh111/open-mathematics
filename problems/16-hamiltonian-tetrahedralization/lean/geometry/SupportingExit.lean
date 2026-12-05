import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A finite family of normalized supports can be compared around a rim
with no assumption that the rim vertices lie in a common plane. -/
namespace SupportingExit

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
abbrev Form (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] ℝ

/-- With the common vertex at the origin, the segment to x meets the
triangle with vertices z,r,s in strictly positive barycentric coordinates. -/
def StrictCross (x z r s : E) : Prop :=
  ∃ g t u v : ℝ, 0 < g ∧ g < 1 ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧
    t+u+v=1 ∧ g • x = t • z + u • r + v • s

/-- L is the current outer support, P and N are its neighbors, and K
vanishes on the two generating rays through the rim edge. -/
structure Sector (x z r s : E) (L P N K : Form E) : Prop where
  span : x ∈ Submodule.span ℝ ({z,r,s} : Set E)
  base_r : K r = 0
  base_s : K s = 0
  base_x : 0 < K x
  base_z : 0 ≤ K z
  on_x : L x = 1
  on_r : L r = 1
  on_s : L s = 1
  prev_r : P r = 1
  prev_s : P s ≤ 1
  prev_x : P x < 1
  next_s : N s = 1
  next_r : N r ≤ 1
  next_x : N x < 1

theorem local_cross {x z r s : E} {L P N K : Form E}
    (h : Sector x z r s L P N K) (hz : L z < 1)
    (hp : L z ≤ P z) (hn : L z ≤ N z) : StrictCross x z r s := by
  obtain ⟨t,y,hy,hx⟩ := Submodule.mem_span_insert.mp h.span
  obtain ⟨u,v,huv⟩ := Submodule.mem_span_pair.mp hy
  have hx' : x = t • z + u • r + v • s := by rw [hx,←huv,add_assoc]
  have eval (F : Form E) : F x = t * F z + u * F r + v * F s := by
    rw [hx']; simp
  have b := eval K
  rw [h.base_r,h.base_s] at b
  have ht : 0 < t := pos_of_mul_pos_left (by linarith only [h.base_x,b] : 0 < t*K z) h.base_z
  have l := eval L
  rw [h.on_x,h.on_r,h.on_s] at l
  have p := eval P
  rw [h.prev_r] at p
  have n := eval N
  rw [h.next_s] at n
  have vp : 0 < v * (1 - P s) := by
    nlinarith only [l,p,h.prev_x,mul_le_mul_of_nonneg_left hp ht.le]
  have up : 0 < u * (1 - N r) := by
    nlinarith only [l,n,h.next_x,mul_le_mul_of_nonneg_left hn ht.le]
  have hv := pos_of_mul_pos_left vp (sub_nonneg.mpr h.prev_s)
  have hu := pos_of_mul_pos_left up (sub_nonneg.mpr h.next_r)
  let w := t+u+v
  have hw : 1 < w := by dsimp [w]; nlinarith only [l,mul_lt_mul_of_pos_left hz ht]
  have hw0 : 0 < w := lt_trans zero_lt_one hw
  refine ⟨1/w,t/w,u/w,v/w,one_div_pos.mpr hw0,(div_lt_one hw0).mpr hw,
    div_pos ht hw0,div_pos hu hw0,div_pos hv hw0,?_,?_⟩
  · rw [← add_div,← add_div]; exact div_self hw0.ne'
  · rw [hx',smul_add,smul_add,smul_smul,smul_smul,smul_smul]
    simp only [one_div,div_eq_mul_inv,one_mul,mul_comm (w⁻¹)]

/-- The predecessor and successor maps need no extra algebraic properties
for this comparison. In the rim application they are cyclic shifts. -/
theorem minimizing_exit {ι : Type*} [Fintype ι]
    (prev next : ι → ι) (x r s : ι → E) (z : E) (L K : ι → Form E)
    (rows : ∀ i, Sector (x i) z (r i) (s i) (L i) (L (prev i)) (L (next i)) (K i))
    (strict : ∃ j, L j z < 1) :
    ∃ i, (∀ j, L i z ≤ L j z) ∧ StrictCross (x i) z (r i) (s i) := by
  obtain ⟨j,hj⟩ := strict
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun k => L k z)
    ⟨j,Finset.mem_univ _⟩
  have hm (a : ι) := hmin a (Finset.mem_univ _)
  exact ⟨i,hm,local_cross (rows i) (lt_of_le_of_lt (hm j) hj) (hm _) (hm _)⟩

#print axioms local_cross
#print axioms minimizing_exit
end SupportingExit
