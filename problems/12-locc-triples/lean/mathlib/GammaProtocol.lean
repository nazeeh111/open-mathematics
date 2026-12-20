import Exterior
import PhaseLift

namespace LOCC.Six
open Matrix Complex LOCC.QuquartTree
noncomputable section

def supportP (w v : V) : Gate := halfProjector (gamma w v)

theorem gamma_axis {w v : V} (hw : dot w w = 1) (hv : dot v v = 1)
    (orth : dot w v = 0) : axis (gamma w v) :=
  ⟨gamma_hermitian orth,(gamma_product hw orth).trans (J_unit' hv),gamma_trace orth⟩

theorem gamma_anti {w v z : V} (hw : dot w w = 1)
    (hv : dot w v = 0) (hz : dot w z = 0) :
    anti (gamma w v) (gamma w z) (dot v z) := by
  unfold anti
  rw [gamma_product hw hz,gamma_product hw hv,clifford]

theorem gamma_comm {w v : V} (hw : dot w w = 1)
    (orth : dot w v = 0) : respects (J w) (gamma w v) :=
  gamma_respects hw orth

theorem support_comm {w v : V} (hw : dot w w = 1)
    (orth : dot w v = 0) : respects (J w) (supportP w v) := by
  have h := gamma_respects hw orth
  change J w * bar ((1/2:ℂ) • ((1:Gate)+gamma w v)) =
    ((1/2:ℂ) • ((1:Gate)+gamma w v)) * J w
  rw [bar_scale,bar_add,bar_unit,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,h,
    Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul]
  simp

theorem support_orthoprojector {w v : V} (hw : dot w w = 1) (hv : dot v v = 1)
    (orth : dot w v = 0) :
    (supportP w v)ᴴ = supportP w v ∧ supportP w v * supportP w v = supportP w v ∧
      trace (supportP w v) = 2 := by
  have h := gamma_axis hw hv orth
  unfold supportP halfProjector
  refine ⟨?_,?_,?_⟩
  · simp [conjTranspose_smul,h.1]
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_one,h.2.1,add_comm (gamma w v) (1 : Gate),← two_smul ℂ,smul_smul,smul_smul]
    norm_num
  · rw [trace_smul,trace_add,trace_one,h.2.2]
    norm_num

theorem support_complement (w v : V) : supportP w v + supportP w (-v) = 1 := by
  unfold supportP halfProjector
  rw [← neg_one_smul ℝ v,gamma_smul,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,
    ← smul_add,add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ,smul_smul]
  norm_num

theorem ip_bound {x y : V} (hx : dot x x = 1) (hy : dot y y = 1) :
    -1 ≤ dot x y ∧ dot x y ≤ 1 := by
  have pos := dot_nonneg (x+y)
  have neg := dot_nonneg (x-y)
  rw [dot_add,dot_add',dot_add',hx,hy,dot_comm y x] at pos
  rw [dot_sub,dot_sub',dot_sub',hx,hy,dot_comm y x] at neg
  constructor <;> linarith only [pos,neg]

def traceFunctional (w : V) (X : Label → Frame) (i j : Label) : V →ₗ[ℝ] ℝ where
  toFun z := (trace (gram X (gamma w z) i j)).re
  map_add' x y := by
    simp only [gamma_add,gram,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re]
  map_smul' a x := by
    simp [gamma_smul,gram,Matrix.mul_smul,Matrix.smul_mul,trace_smul]

theorem cyclic_trace_zero {X : Label → Frame} {H : Gate}
    (herm : Hᴴ = H) (h₀ : trace (gram X H 0 1) = 0)
    (h₁ : trace (gram X H 1 2) = 0) (h₂ : trace (gram X H 2 0) = 0) :
    ∀ i j, i ≠ j → trace (gram X H i j) = 0 := by
  have swap (i j : Label) (h : trace (gram X H i j) = 0) :
      trace (gram X H j i) = 0 := by
    have eq := congrArg star h
    rw [← trace_conjTranspose,star_zero] at eq
    simpa only [gram,conjTranspose_mul,conjTranspose_conjTranspose,herm,Matrix.mul_assoc] using eq
  have all : ∀ i : Label, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  intro i j ne
  rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact h₀
  · exact swap 2 0 h₂
  · exact swap 0 1 h₀
  · exact (ne rfl).elim
  · exact h₁
  · exact h₂
  · exact swap 1 2 h₁
  · exact (ne rfl).elim

theorem filter_direction {w : V} (hw : dot w w = 1) {X : Label → Frame}
    (hx : ∀ i, intertwines (J w) (X i)) :
    ∃ v : V, dot v v = 1 ∧ dot w v = 0 ∧
      ∀ i j, i ≠ j → trace (gram X (gamma w v) i j) = 0 := by
  let f := traceFunctional w X
  let constraints := (functional w).prod ((f 0 1).prod ((f 1 2).prod (f 2 0)))
  obtain ⟨v,hv,hc⟩ := unit_kernel constraints (by simp [Module.finrank_prod])
  change (dot v w, f 0 1 v, f 1 2 v, f 2 0 v) = (0,0,0,0) at hc
  simp only [Prod.mk.injEq] at hc
  obtain ⟨orth,h₀,h₁,h₂⟩ := hc
  have h : dot w v = 0 := by rw [dot_comm,orth]
  have zero (i j : Label) (e : f i j v = 0) : trace (gram X (gamma w v) i j) = 0 := by
    apply Complex.ext
    · exact e
    · exact quat_real_trace (quaternionic_gram (J_transpose w) hx (gamma_comm hw h) i j)
  exact ⟨v,hv,h,cyclic_trace_zero (gamma_hermitian h) (zero _ _ h₀)
    (zero _ _ h₁) (zero _ _ h₂)⟩

structure Supports (w : V) (n : Label → V) : Prop where
  unit : dot w w = 1
  units : ∀ i, dot (n i) (n i) = 1
  orth : ∀ i, dot w (n i) = 0
  score : 1+dot (n 1) (n 2)+dot (n 2) (n 0)+dot (n 1) (n 0) < 0

theorem Supports.negate {w : V} {n : Label → V} (h : Supports w n) :
    Supports w (fun i => -n i) := by
  refine ⟨h.unit,?_,?_,?_⟩
  · intro i
    rw [← neg_one_smul ℝ (n i),dot_smul,dot_smul',h.units]
    norm_num
  · intro i
    rw [← neg_one_smul ℝ (n i),dot_smul',h.orth,mul_zero]
  · simpa only [← neg_one_smul ℝ (n _),dot_smul,dot_smul',neg_one_mul,neg_neg] using h.score

theorem aligned_continuation {w : V} {n : Label → V} (h : Supports w n)
    {X : Label → Frame} (hx : ∀ i, intertwines (J w) (X i))
    (points : ∀ i, X i * (X i)ᴴ = supportP w (n i))
    (traces : ∀ i j, i ≠ j → trace ((X i)ᴴ * X j) = 0) :
    continuation X := by
  obtain ⟨v,hv,hwv,vanish⟩ := filter_direction h.unit hx
  have hh := gamma_axis h.unit hv hwv
  apply filter_continuation (J_transpose w) hx hh (gamma_comm h.unit hwv) traces vanish
  simp only [points,supportP]
  exact cycle_signs hh
    (gamma_axis h.unit (h.units 1) (h.orth 1))
    (gamma_axis h.unit (h.units 2) (h.orth 2))
    (gamma_axis h.unit (h.units 0) (h.orth 0))
    (gamma_anti h.unit (h.orth 1) (h.orth 2))
    (gamma_anti h.unit (h.orth 2) (h.orth 0))
    (gamma_anti h.unit (h.orth 1) (h.orth 0))
    h.score (gamma_anti h.unit hwv (h.orth 1)) (gamma_anti h.unit hwv (h.orth 2))
    (gamma_anti h.unit hwv (h.orth 0)) (ip_bound hv (h.units 1))
    (ip_bound hv (h.units 2)) (ip_bound hv (h.units 0))

theorem support_continuation {w : V} {n : Label → V} (h : Supports w n)
    {X : Label → Frame} (iso : ∀ i, (X i)ᴴ * X i = 1)
    (points : ∀ i, X i * (X i)ᴴ = supportP w (n i))
    (traces : ∀ i j, i ≠ j → trace ((X i)ᴴ * X j) = 0) :
    continuation X := by
  have phase (i : Label) := phase_intertwines (J_transpose w) (J_unit h.unit)
    (iso i) (by rw [points]; exact support_comm h.unit (h.orth i))
  let c := fun i => Classical.choose (phase i)
  have ph (i : Label) : star (c i)*c i=1 ∧ intertwines (J w) (c i • X i) :=
    Classical.choose_spec (phase i)
  apply phase_continuation (fun i => (ph i).1)
  apply aligned_continuation h (fun i => (ph i).2)
  · intro i
    rw [phase_support (ph i).1,points]
  · intro i j ne
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
      traces i j ne,smul_zero,smul_zero]

end
#print axioms support_continuation
end LOCC.Six
