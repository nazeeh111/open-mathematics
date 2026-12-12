import GTZ.Ranges
import GTZ.Boxes

/-!
The invariants for the ordered chart, signed cofactor calculation and
three row expansions of the determinant. The coordinates are reals
throughout. The integers used by Grid need not represent them exactly.
-/
noncomputable section
namespace GTZ.Grid

def point (p : Vector20) : Vector20 := fun i => M * p i
variable {p : Vector20} {v : Box}

theorem monotone_point {i j : Index} (h : p i ≤ p j) : point p i ≤ point p j :=
  mul_le_mul_of_nonneg_left h M_pos.le

theorem magnitude_point {i : Index} (h : |p i| ≤ p 1) : |point p i| ≤ point p 1 :=
  (abs_mul M (p i)).le.trans ((congrArg (fun y => y*|p i|) (abs_of_pos M_pos)).le.trans
    (mul_le_mul_of_nonneg_left h M_pos.le))

theorem initial (hc : Coordinates p) (hb : ∀ i, |p i| ≤ 1)
    (ho : OrderedBox p) : Has start (point p) :=
  fun i =>
    have e : start.get i = (if i = 0 then ⟨N,N⟩ else if i = 1 then ⟨740000,N⟩
        else if i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 7 then ⟨0,N⟩ else ⟨-N,N⟩ : Span) := by
      change start[i.val] = _
      rw [start,Vector.getElem_ofFn]
    have hh := abs_le.mp (hb i)
    have bound : (-N : ℤ) ≤ (point p i : ℝ) ∧ point p i ≤ (N:ℝ) := by
      simpa only [point, Int.cast_neg, mul_one, mul_neg, M] using
        And.intro (mul_le_mul_of_nonneg_left hh.1 M_pos.le) (mul_le_mul_of_nonneg_left hh.2 M_pos.le)
    have hz : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 7 → 0 ≤ p i :=
      fun h => h.elim (fun z => z.symm ▸ ho.row_sign.trans ho.upper_row)
        (fun h' => h'.elim (fun z => z.symm ▸ ho.row_sign)
          (fun h'' => h''.elim (fun z => z.symm ▸ ho.col_sign.trans ho.left_col)
            (fun z => z.symm ▸ ho.col_sign)))
    by
      rw [e]
      split
      next h => simp only [h, Span.Holds, point, M, hc.one, mul_one, le_refl, and_self]
      next =>
        split
        next h =>
          refine ⟨?_,bound.2⟩
          have hlo := mul_le_mul_of_nonneg_left ho.lower M_pos.le
          rw [h]
          change ((740000:ℤ):ℝ) ≤ M * p 1
          exact le_trans (by norm_num [M,N]) hlo
        next =>
          split
          next h => exact ⟨by simpa only [Int.cast_zero] using mul_nonneg M_pos.le (hz h),bound.2⟩
          next => exact bound

theorem arrange_preserves (hv : Has v (point p)) (ho : OrderedBox p) :
    Has (arrange v) (point p) :=
  have h := ho.largest
  have h1 := hv.ordered 2 3 (monotone_point ho.upper_row)
  have h2 := h1.ordered 4 7 (monotone_point ho.left_col)
  have h3 := h2.ordered 2 4 (monotone_point ho.orient)
  have h4 := h3.ordered 1 2 (monotone_point ((le_abs_self _).trans h.2.1))
  have h5 := h4.dom 5 (magnitude_point h.2.2.2.2.1)
  have h6 := h5.dom 6 (magnitude_point h.2.2.2.2.2.1)
  have h8 := h6.dom 8 (magnitude_point h.2.2.2.2.2.2.2.1)
  h8.dom 9 (magnitude_point h.2.2.2.2.2.2.2.2)

theorem cof_preserves (hv : Has v (point p)) (t a b c d : Ix)
    (h : p t = p a * p b - p c * p d) : Has (cof v t a b c d) (point p) :=
  have eq : M * point p t = point p a * point p b - point p c * point p d := by
    simp only [point,h]
    ring
  hv.clip t (Span.Holds.scale (eq.symm ▸
    ((hv a).prod (hv b)).sub ((hv c).prod (hv d))))

theorem expand_preserves (hv : Has v (point p)) (a b c : Ix)
    (h : p 10 = p a * p (flip a) + p b * p (flip b) + p c * p (flip c)) :
    Has (expand v a b c) (point p) :=
  have eq : M * point p 10 = point p a * point p (flip a) +
      point p b * point p (flip b) + point p c * point p (flip c) := by
    simp only [point,h]
    ring
  have g := fun i => (hv i).prod (hv (flip i))
  hv.clip 10 (Span.Holds.scale (eq.symm ▸ ((g a).add (g b)).add (g c)))

theorem middle_expansion (h : Coordinates p) :
    p 10 = p 4 * p 14 + p 5 * p 15 + p 6 * p 16 := by
  rw [h.det, h.c11, h.c12, h.c13, h.c21, h.c22, h.c23]
  ring

set_option maxHeartbeats 3000000 in
theorem algebra_preserves (hv : Has v (point p)) (h : Coordinates p) (ho : OrderedBox p) :
    Has (algebra v) (point p) :=
  have h0 := arrange_preserves hv ho
  have h1 := cof_preserves h0 11 5 9 6 8 h.c11
  have h2 := cof_preserves h1 12 6 7 4 9 h.c12
  have h3 := cof_preserves h2 13 4 8 5 7 h.c13
  have h4 := cof_preserves h3 14 3 8 2 9 h.c21
  have h5 := cof_preserves h4 15 1 9 3 7 h.c22
  have h6 := cof_preserves h5 16 2 7 1 8 h.c23
  have h7 := cof_preserves h6 17 2 6 3 5 h.c31
  have h8 := cof_preserves h7 18 3 4 1 6 h.c32
  have h9 := cof_preserves h8 19 1 5 2 4 h.c33
  have f := expand_preserves h9 1 2 3 h.det
  have m := expand_preserves f 4 5 6 (middle_expansion h)
  expand_preserves m 7 8 9 h.last

theorem decimal_large {s : Span} {x : ℝ} (h : s.Holds (M*x)) (b : large s = true) :
    3/5 < |x| :=
  have hh : (600000:ℤ) < s.lo ∨ s.hi < -600000 := of_decide_eq_true b
  have hl := h.1
  have hu := h.2
  hh.elim
    (fun a => (lt_of_lt_of_le (show (3:ℝ)/5 < x from by
      have h' := (Int.cast_lt (R := ℝ) |>.mpr a).trans_le hl
      norm_num [M,N] at h'
      linarith only [h']) (le_abs_self _)))
    (fun a => (lt_of_lt_of_le (show (3:ℝ)/5 < -x from by
      have h' := hu.trans_lt (Int.cast_lt.mpr a)
      norm_num [M,N] at h'
      linarith only [h']) (neg_le_abs _)))

theorem decimal_small {s : Span} {x : ℝ} (h : s.Holds (M*x)) (b : small s = true) :
    |x| ≤ 1/400 :=
  have hh : (-2500:ℤ) ≤ s.lo ∧ s.hi ≤ 2500 := of_decide_eq_true b
  have hl := (Int.cast_le.mpr hh.1).trans h.1
  have hu := h.2.trans (Int.cast_le.mpr hh.2)
  by
    norm_num [M,N] at hl hu
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

theorem all_labels : ∀ i : Ix, i ∈ labels := by decide +kernel

theorem terminal_sound (hv : Has v (point p)) (ht : terminal v = true) :
    ∃ s : Shape, s.contains p :=
  (List.any_eq_true.mp (Bool.and_eq_true_iff.mp ht).2).elim fun s hs =>
    ⟨s,fun i =>
      have good := List.all_eq_true.mp (show accepts v s = true from hs.2) i (all_labels i)
      if h : s.active i then by
        simp only [if_pos h] at good ⊢
        exact decimal_large (hv i) good
      else by
        simp only [if_neg h] at good ⊢
        exact decimal_small (hv i) good⟩

end GTZ.Grid
