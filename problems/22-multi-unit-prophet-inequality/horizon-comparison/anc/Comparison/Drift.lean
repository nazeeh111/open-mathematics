import Comparison.CompleteCell

/-! A monotone difference between a moving line and a child needs
only one endpoint test. A neighbor can supply that endpoint. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
set_option maxHeartbeats 4500000
set_option maxRecDepth 6400

def joins (a b : Block) : Bool := decide (a.b=b.a ∧ a.v.r=b.v.l)

variable {r c a b : Block} {x t : ℝ}

theorem join_value (j : joins a b = true) (r : Block) (t : ℝ) :
    excess r a t 1 = excess r b t 0 := by
  rw [joins,decide_eq_true_eq] at j
  simp [excess,ordinate,position,Three.real,Controls.atPoint,lerp,j.1,j.2]

def falls (r c : Block) : Bool :=
  decide (c.v.m-c.v.l ≤ r.a*(c.b-c.a) ∧ c.v.r-c.v.m ≤ r.a*(c.b-c.a) ∧
    c.v.m-c.v.l ≤ r.b*(c.b-c.a) ∧ c.v.r-c.v.m ≤ r.b*(c.b-c.a))

theorem falls_step (h : falls r c = true) (u : t ∈ Icc (0:ℝ) 1) (v : x ∈ Icc (0:ℝ) 1) :
    excess r c t 0 ≤ excess r c t x := by
  rw [falls,decide_eq_true_eq] at h
  have m : (c.v.m:ℝ)-c.v.l ≤ position r t*((c.b:ℝ)-c.a) := by
    have a₀ := (Int.cast_le (R:=ℝ)).mpr h.1
    have a₁ := (Int.cast_le (R:=ℝ)).mpr h.2.2.1
    push_cast at a₀ a₁
    unfold position lerp
    linarith only [mul_le_mul_of_nonneg_left a₀ (sub_nonneg.mpr u.2),mul_le_mul_of_nonneg_left a₁ u.1]
  have n : (c.v.r:ℝ)-c.v.m ≤ position r t*((c.b:ℝ)-c.a) := by
    have a₀ := (Int.cast_le (R:=ℝ)).mpr h.2.1
    have a₁ := (Int.cast_le (R:=ℝ)).mpr h.2.2.2
    push_cast at a₀ a₁
    unfold position lerp
    linarith only [mul_le_mul_of_nonneg_left a₀ (sub_nonneg.mpr u.2),mul_le_mul_of_nonneg_left a₁ u.1]
  have w := mul_le_mul_of_nonneg_left m (mul_nonneg v.1 (show 0 ≤ 2-x by linarith [v.2]))
  have z := mul_le_mul_of_nonneg_left n (sq_nonneg x)
  simp only [excess,ordinate,position,Three.real,Controls.atPoint,lerp,div_one] at w z ⊢
  linarith only [w,z]

def rises (r c : Block) : Bool :=
  decide (r.a*(c.b-c.a) ≤ c.v.m-c.v.l ∧ r.a*(c.b-c.a) ≤ c.v.r-c.v.m ∧
    r.b*(c.b-c.a) ≤ c.v.m-c.v.l ∧ r.b*(c.b-c.a) ≤ c.v.r-c.v.m)

theorem rises_step (h : rises r c = true) (u : t ∈ Icc (0:ℝ) 1) (v : x ∈ Icc (0:ℝ) 1) :
    excess r c t 1 ≤ excess r c t x := by
  rw [rises,decide_eq_true_eq] at h
  have m : position r t*((c.b:ℝ)-c.a) ≤ (c.v.m:ℝ)-c.v.l := by
    have a₀ := (Int.cast_le (R:=ℝ)).mpr h.1
    have a₁ := (Int.cast_le (R:=ℝ)).mpr h.2.2.1
    push_cast at a₀ a₁
    unfold position lerp
    linarith only [mul_le_mul_of_nonneg_left a₀ (sub_nonneg.mpr u.2),mul_le_mul_of_nonneg_left a₁ u.1]
  have n : position r t*((c.b:ℝ)-c.a) ≤ (c.v.r:ℝ)-c.v.m := by
    have a₀ := (Int.cast_le (R:=ℝ)).mpr h.2.1
    have a₁ := (Int.cast_le (R:=ℝ)).mpr h.2.2.2
    push_cast at a₀ a₁
    unfold position lerp
    linarith only [mul_le_mul_of_nonneg_left a₀ (sub_nonneg.mpr u.2),mul_le_mul_of_nonneg_left a₁ u.1]
  have w := mul_le_mul_of_nonneg_left m (sq_nonneg (1-x))
  have z := mul_le_mul_of_nonneg_left n (mul_nonneg (sub_nonneg.mpr v.2) (add_nonneg zero_le_one v.1))
  simp only [excess,ordinate,position,Three.real,Controls.atPoint,lerp,div_one] at w z ⊢
  linarith only [w,z]

theorem left_covers (j : joins a c = true) (f : falls r c = true) (p : r.test a = true) :
    r.test c = true := by
  apply (exact_test _ _).mpr
  intro t ht x hx
  rw [exact_test] at p
  exact (p t ht 1 ⟨zero_le_one,le_rfl⟩).trans
    ((join_value j r t).le.trans (falls_step f ht hx))

theorem right_covers (j : joins c b = true) (f : rises r c = true) (p : r.test b = true) :
    r.test c = true := by
  apply (exact_test _ _).mpr
  intro t ht x hx
  rw [exact_test] at p
  exact (p t ht 0 ⟨le_rfl,zero_le_one⟩).trans
    ((join_value j r t).ge.trans (rises_step f ht hx))

#print axioms left_covers
#print axioms right_covers
end Prophet58.Encounter.Wait.Integer
