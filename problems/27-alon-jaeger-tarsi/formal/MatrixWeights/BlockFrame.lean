import MatrixWeights.BlockProof

/-!
# Conversion of positive two by two matrices to weighted directions

A triangular change of the two directions over a letter keeps the
span unchanged. The positive pivots are x and y - t^2/x.
-/
namespace AJT.Weights
open Finset
noncomputable section
variable {p s m d h : ℕ} (G : Geometry p s m d)

namespace Geometry
def base (a : Slots s m) (i : Fin d) := (G.dir a i : ℝ)
def shear (l : Fin m → ℝ) : Slots s m → Fin d → ℝ :=
  Sum.elim (fun a i => (G.v a i : ℝ))
    (Sum.elim (fun a => (fun i => (G.f a i : ℝ)) + l a • (fun i => (G.g a i : ℝ)))
      (fun a i => (G.g a i : ℝ)))

lemma same_shear (l : Fin m → ℝ) : Same G.labels G.base (G.shear l) := by
  intro f b
  have e (a : Fin m) :
      f (G.shear l (.inr (.inl a))) =
        f (G.base (.inr (.inl a))) + l a * f (G.base (.inr (.inr a))) := by
    simp only [shear,base,dir,Sum.elim_inr,Sum.elim_inl,map_add,map_smul,smul_eq_mul]
    rfl
  constructor
  · rintro ⟨a|a|a,ha,na⟩
    · exact ⟨.inl a,ha,na⟩
    · by_cases right : f (G.base (.inr (.inr a))) = 0
      · refine ⟨.inr (.inl a),ha,?_⟩
        rw [e,right,mul_zero,add_zero]
        exact na
      · exact ⟨.inr (.inr a),ha,right⟩
    · exact ⟨.inr (.inr a),ha,na⟩
  · rintro ⟨a|a|a,ha,na⟩
    · exact ⟨.inl a,ha,na⟩
    · by_cases right : f (G.base (.inr (.inr a))) = 0
      · rw [e,right,mul_zero,add_zero] at na
        exact ⟨.inr (.inl a),ha,na⟩
      · exact ⟨.inr (.inr a),ha,right⟩
    · exact ⟨.inr (.inr a),ha,na⟩

def balanced (z : ℝ) (b : ZMod p) : Prop :=
  ∃ w : Slots s m → ℝ, ∃ u : Slots s m → Fin d → ℝ,
    (∀ a, 0 < w a) ∧ Same G.labels G.base u ∧
      ∀ i j t, ∑ a, w a * u a i * u a j * wave z (G.labels a * b + t) = 0

variable [NeZero p] {z : ℝ} {b : ZMod p}
lemma balanced.neg (hb : G.balanced z b) : G.balanced z (-b) := by
  obtain ⟨w,u,pos,same,cancel⟩ := hb
  refine ⟨w,u,pos,same,fun i j t => ?_⟩
  rw [← cancel i j (-t)]
  apply Fintype.sum_congr
  intro a
  rw [show G.labels a * -b + t = -(G.labels a*b + -t) by ring,wave_even]

private lemma two_by_two (x y t u v a b w : ℝ) (h : 0 < x) :
    x*(u+(t/x)*a)*(v+(t/x)*b)*w + (y-t*t/x)*a*b*w =
      x*u*v*w + (y*a*b*w + t*(u*b+v*a)*w) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply (mul_right_cancel₀ (pow_ne_zero 2 h.ne') : _ * x^2 = _ * x^2 → _)
  have hx := inv_mul_cancel₀ h.ne'
  linear_combination
    (x^2*t*v*a*w + x^2*t*u*b*w + x*t^2*a*b*w*(x*x⁻¹)) * hx

lemma balanced_of_blocks {c e : ℕ → ℤ} {q : ℤ} (hq : 0 < q)
    (odd : p = 2*h+1) (rootEq : C z (h+1) = C z h)
    (approx : ∀ n, n ≤ h → |(q : ℝ)*C z n - c n| ≤ e n)
    {r : Scalars p s m} (pos : Scalars.pos c e r = true) (test : Scalars.zeroTest G b r = true) :
    G.balanced z b := by
  have hp := r.valid z odd hq approx pos
  let x (a : Fin m) := realEval z (r.x a)
  let y (a : Fin m) := realEval z (r.y a)
  let t (a : Fin m) := realEval z (r.t a)
  let l (a : Fin m) := t a / x a
  let w : Slots s m → ℝ := Sum.elim (fun a => realEval z (r.line a))
    (Sum.elim x (fun a => y a - t a*t a/x a))
  have hpos (a : Slots s m) : 0 < w a := by
    rcases a with a|a|a
    · exact hp.1 a
    · exact (hp.2 a).1
    · refine sub_pos.mpr ((div_lt_iff₀ (hp.2 a).1).mpr ?_)
      change t a*t a < y a*x a
      rw [mul_comm (y a)]
      exact (hp.2 a).2
  refine ⟨w,G.shear l,hpos,G.same_shear l,fun i j v => ?_⟩
  have eq := r.expanded G b z odd rootEq pos test i j v
  simp only [Fintype.sum_sum_type, w, shear, labels, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sum_add_distrib]
  rw [← eq]
  congr 1
  rw [← sum_add_distrib,← sum_add_distrib]
  apply Fintype.sum_congr
  intro a
  exact two_by_two (x a) (y a) (t a) _ _ _ _ _ (hp.2 a).1

end Geometry

theorem block_frame [Fact p.Prime] {a q : ℤ} (hq : 0 < q) (ha : 0 ≤ a) (au : a+1 < 2*q)
    (odd : p = 2*h+1)
    (sa : q*num a q h < num a q (h+1))
    (sb : num (a+1) q (h+1) < q*num (a+1) q h)
    {c e : ℕ → ℤ} (c0 : c 0 = 2*q) (c1 : c 1 = a)
    (e0 : e 0 = 0) (e1 : e 1 = 1)
    (steps : (allF fun k : Fin (h-1) => decide (stepBound a q c e k.val)) = true)
    {v : Slots s m → Fin d → ℤ} {k : ℤ}
    (dual : G.dualTest v k = true) (r : Fin h → Scalars p s m)
    (rows : ∀ i : Fin h, Scalars.pos c e (r i) = true ∧
      Scalars.zeroTest G (↑(i.val+1)) (r i) = true) :
    Nonempty (Frame (ZMod p) (Slots s m) (Fin d)) := by
  obtain ⟨z,lo,hi,r0⟩ := root_of_integer_signs a q h hq sa sb
  have ne : z ≠ 2 := by
    have h1 : (a : ℝ)+1 < 2*q := by exact_mod_cast au
    intro he
    rw [he,mul_comm] at hi
    exact (not_le_of_gt h1) hi
  have stepCheck (i : ℕ) (hi : i+2 ≤ h) : stepBound a q c e i :=
    of_decide_eq_true (allF_iff.mp steps ⟨i,by omega⟩)
  have approx := trace_enclosure a q h hq ha au z lo hi c e c0 c1 e0 e1 stepCheck
  have good (b : ZMod p) (hb : b ≠ 0) : G.balanced z b := by
    obtain ⟨j,hj,hb'⟩ := half_nat odd b
    cases j with
    | zero => simp only [Nat.cast_zero,neg_zero,or_self] at hb'; exact (hb hb').elim
    | succ j =>
      have row := rows ⟨j,by omega⟩
      have gj := G.balanced_of_blocks hq odd r0 approx row.1 row.2
      rcases hb' with h'|h' <;> rw [h']
      · exact gj
      · exact Geometry.balanced.neg G gj
  exact ⟨{ C := wave z
           mean := wave_mean z odd r0 ne
           unit := wave_zero z
           letter := G.labels
           u := G.base
           v := fun a i => (v a i : ℝ) / k
           dual := G.dual dual
           cancel := good }⟩

end
end AJT.Weights
