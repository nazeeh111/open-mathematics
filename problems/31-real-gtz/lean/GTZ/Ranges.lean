import GTZ.Grid
import GTZ.Intervals

/-!
Each span encloses a real numerator. This convention permits the same
invariant to be used at both scales. All division is rounded outwards.
-/
noncomputable section
namespace GTZ.Grid

def Span.Holds (s : Span) (x : ℝ) : Prop := (s.lo : ℝ) ≤ x ∧ x ≤ s.hi
def Has (v : Box) (p : Fin 20 → ℝ) : Prop := ∀ i, (v.get i).Holds (p i)

theorem down_le (z d : ℤ) (hd : 0 < d) :
    ((z / d : ℤ) : ℝ) ≤ (z:ℝ) / d :=
  (le_div_iff₀ (show (0:ℝ) < d from Int.cast_pos.mpr hd)).mpr (by
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr (Int.ediv_mul_le z hd.ne'))

theorem le_up (z d : ℤ) (hd : 0 < d) :
    (z:ℝ) / d ≤ (up z d : ℝ) := by
  simpa only [up, Int.cast_neg, neg_div, neg_neg] using neg_le_neg (down_le (-z) d hd)

def M : ℝ := (N:ℝ)
theorem M_pos : 0 < M := Int.cast_pos.mpr (by decide : 0 < N)

namespace Span.Holds

variable {s t : Span} {x y : ℝ}

theorem inter (a : s.Holds x) (b : t.Holds x) : (s.inter t).Holds x := by
  simpa only [Holds, Span.inter, Int.cast_max, Int.cast_min] using
    And.intro (max_le a.1 b.1) (le_min a.2 b.2)

theorem add (a : s.Holds x) (b : t.Holds y) : (s.add t).Holds (x+y) := by
  simpa only [Holds, Span.add, Int.cast_add] using
    And.intro (add_le_add a.1 b.1) (add_le_add a.2 b.2)

theorem sub (a : s.Holds x) (b : t.Holds y) : (s.sub t).Holds (x-y) := by
  simpa only [Holds, Span.sub, Int.cast_sub] using
    And.intro (sub_le_sub a.1 b.2) (sub_le_sub a.2 b.1)

theorem prod (a : s.Holds x) (b : t.Holds y) : (s.prod t).Holds (x*y) := by
  simp only [Holds, Span.prod, Int.cast_min, Int.cast_max, Int.cast_mul]
  exact product_range a b
    ⟨min_le_of_left_le (min_le_left _ _), le_max_of_le_left (le_max_left _ _)⟩
    ⟨min_le_of_left_le (min_le_right _ _), le_max_of_le_left (le_max_right _ _)⟩
    ⟨min_le_of_right_le (min_le_left _ _), le_max_of_le_right (le_max_left _ _)⟩
    ⟨min_le_of_right_le (min_le_right _ _), le_max_of_le_right (le_max_right _ _)⟩

theorem sq (a : s.Holds x) : s.sq.Holds (x^2) :=
  have hl : max 0 (max (s.lo:ℝ) (-(s.hi:ℝ))) ≤ |x| :=
    max_le (abs_nonneg x) (max_le (a.1.trans (le_abs_self _))
      ((neg_le_neg a.2).trans (neg_le_abs _)))
  have hh : |x| ≤ max (s.hi:ℝ) (-(s.lo:ℝ)) :=
    abs_eq_max_neg.le.trans (max_le_max a.2 (neg_le_neg a.1))
  by
    simp only [Holds, Span.sq, Int.cast_mul, Int.cast_max, Int.cast_zero, Int.cast_neg]
    rw [← sq_abs x, pow_two]
    exact ⟨mul_self_le_mul_self (le_max_left _ _) hl, mul_self_le_mul_self (abs_nonneg _) hh⟩

theorem scale (a : s.Holds (M*x)) : s.scaleDown.Holds x :=
  have hd : 0 < N := by decide
  have eq : M*x / M = x := mul_div_cancel_left₀ _ M_pos.ne'
  ⟨(down_le s.lo N hd).trans ((div_le_div_of_nonneg_right a.1 M_pos.le).trans eq.le),
   eq.ge.trans ((div_le_div_of_nonneg_right a.2 M_pos.le).trans (le_up s.hi N hd))⟩

theorem trimHi {q : ℤ} (a : s.Holds x) (b : x^2 ≤ (q:ℝ)) :
    (Grid.trimHi s q).Holds x := by
  let r : ℤ := if q = 0 then 0 else root (q-1) + 1
  change (if 0 ≤ r ∧ q ≤ r*r then s.inter ⟨-r,r⟩ else s).Holds x
  split
  next h =>
    apply a.inter
    have he : (0 : ℝ) ≤ (r:ℝ) := Int.cast_nonneg.mpr h.1
    have hu := b.trans (Int.cast_le.mpr h.2)
    rw [Int.cast_mul, ← pow_two] at hu
    simpa only [Holds, Int.cast_neg] using
      abs_le.mp ((sq_le_sq.mp hu).trans (abs_of_nonneg he).le)
  next => exact a

theorem trimLo {q : ℤ} (a : s.Holds x) (b : (q:ℝ) ≤ x^2) :
    (Grid.trimLo s q).Holds x := by
  simp only [Grid.trimLo]
  split
  next h =>
    have hl := (Int.cast_le.mpr h).trans b
    rw [Int.cast_mul, ← pow_two] at hl
    have law := square_lift a.1 a.2 hl (sq_abs x).ge (abs_nonneg x)
    constructor
    · dsimp only
      split
      next e =>
        have ne := Int.cast_lt (R := ℝ) |>.mpr e
        rw [Int.cast_neg] at ne
        rw [Int.cast_max]
        exact max_le a.1 (law.2.2.1 ne)
      next => exact a.1
    · dsimp only
      split
      next e =>
        rw [Int.cast_min,Int.cast_neg]
        exact le_min a.2 (law.2.2.2 (Int.cast_lt.mpr e))
      next => exact a.2
  next => exact a

theorem lift (a : s.Holds x) (b : t.Holds (x^2)) : (Grid.lift s t).Holds x :=
  have h : (if t.hi < s.sq.hi then Grid.trimHi s t.hi else s).Holds x :=
    if hc : t.hi < s.sq.hi then by rw [if_pos hc]; exact a.trimHi b.2
    else by rw [if_neg hc]; exact a
  if hc : s.sq.lo < t.lo then by
    simp only [Grid.lift,if_pos hc]
    exact h.trimLo b.1
  else by
    simp only [Grid.lift,if_neg hc]
    exact h

end Span.Holds


namespace Has

variable {v w : Box} {p : Ix → ℝ}

theorem write (hv : Has v p) (i : Ix) {x : Span} (h : x.Holds (p i)) :
    Has (put v i x) p :=
  fun j => by
    change ((v.set i.val x i.isLt)[j.val]).Holds (p j)
    if he : i = j then
      subst j
      rw [Vector.getElem_set_self]
      exact h
    else
      rw [Vector.getElem_set_ne i.isLt j.isLt (fun e => he (Fin.ext e))]
      exact hv j

theorem clip (hv : Has v p) (i : Ix) {x : Span} (h : x.Holds (p i)) :
    Has (Grid.clip v i x) p :=
  hv.write i ((hv i).inter h)

theorem sweep (hv : Has v p) (js : List Ix) (f : Ix → Span)
    (h : ∀ j ∈ js, (f j).Holds (p j)) : Has (Grid.sweep v js f) p := by
  induction js generalizing v with
  | nil => exact hv
  | cons i js ih =>
    exact ih (hv.clip i (h i List.mem_cons_self)) (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem consistent (hv : Has v p) : coherent v = true :=
  List.all_eq_true.mpr fun i _ => decide_eq_true (Int.cast_le (R := ℝ) |>.mp
    ((hv i).1.trans (hv i).2))

theorem squares (hv : Has v p) : Has (v.map Span.sq) (fun i => p i ^ 2) :=
  fun i => by
    change ((v.map Span.sq)[i.val]).Holds (p i ^ 2)
    rw [Vector.getElem_map]
    exact (hv i).sq

theorem lifted (hv : Has v p) (hw : Has w (fun i => p i ^ 2)) :
    Has (liftBox v w) p :=
  fun i => by
    change (Vector.ofFn (fun j : Ix => if j = 0 then v.get j else
      Grid.lift (v.get j) (w.get j)))[i.val].Holds (p i)
    rw [Vector.getElem_ofFn]
    split
    next => exact hv i
    next => exact (hv i).lift (hw i)

theorem ordered (hv : Has v p) (i j : Ix) (h : p j ≤ p i) :
    Has (Grid.ordered v i j) p :=
  (hv.write i (x := ⟨max (v.get i).lo (v.get j).lo, (v.get i).hi⟩)
    ⟨by rw [Int.cast_max]; exact max_le (hv i).1 ((hv j).1.trans h), (hv i).2⟩).write j
      ⟨(hv j).1, by rw [Int.cast_min]; exact le_min (hv j).2 (h.trans (hv i).2)⟩

theorem dom (hv : Has v p) (i : Ix) (h : |p i| ≤ p 1) : Has (Grid.dom v i) p :=
  have hh := abs_le.mp (h.trans (hv 1).2)
  have hl := abs_le.mp h
  (hv.clip 1 (x := ⟨max (v.get i).lo (-(v.get i).hi), (v.get 1).hi⟩)
    ⟨by
      simp only [Int.cast_max,Int.cast_neg]
      exact max_le ((hv i).1.trans hl.2) (neg_le.mp (hl.1.trans (hv i).2))
    ,(hv 1).2⟩).clip i ⟨by rw [Int.cast_neg]; exact hh.1,hh.2⟩

theorem split (hv : Has v p) (i : Ix) (m : ℤ) :
    Has (left v i m) p ∨ Has (right v i m) p :=
  (closed_cut (hv i) m).elim (fun h => Or.inl (hv.write i h)) fun h => Or.inr (hv.write i h)

end Has

end GTZ.Grid
