import Fourth

/-! Changing entire columns.

The change in any individual correlation is constant on fibers of the
quotient. This proves that a successful replacement on the quotient
preserves every original correlation equation. The result concerns
actual signs and does not require any multiplier.
-/

namespace Legendre.Completion

open Finset

section Quotient

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
  [Fintype H] [DecidableEq H]

/-- The difference is a function on the quotient. -/
def ColumnChange (p : G →+ H) (x y : G → ℤ) : Prop :=
  ∀ i j, p i = p j → y i - x i = y j - x j

private theorem shifted (x y : G → ℤ) (s : G) :
    (∑ i, x i * y (i+s)) = ∑ i, x (i-s) * y i := by
  simpa using (Equiv.sum_comp (Equiv.addRight s) (fun i => x (i-s) * y i))

theorem compare (x y : G → ℤ) (s : G) :
    corr y s - corr x s =
      (∑ i, y i * (y (i+s) - x (i+s))) +
      ∑ i, (y (i-s) - x (i-s)) * x i := by
  have e := shifted (fun i => y i - x i) x s
  rw [← e]
  unfold corr
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype H] [DecidableEq H] in
theorem equal_change {p : G →+ H} {x y : G → ℤ} (h : ColumnChange p x y)
    {s t : G} (e : p s = p t) :
    corr y s - corr x s = corr y t - corr x t := by
  rw [compare,compare x y t]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [h (i+s) (i+t) (by simp [e])]
  · apply sum_congr rfl
    intro i _
    rw [h (i-s) (i-t) (by simp [e])]

theorem scale {p : G →+ H} {x y : G → ℤ} (h : ColumnChange p x y)
    {m : ℕ} (size : ∀ j, (univ.filter fun i => p i = j).card = m) (s : G) :
    corr (project p y) (p s) - corr (project p x) (p s) =
      (m : ℤ) * (corr y s - corr x s) := by
  rw [project_corr,project_corr]
  unfold project
  rw [← sum_filter, ← sum_filter, ← sum_sub_distrib]
  calc
    _ = ∑ _i ∈ univ.filter (fun i => p i = p s), (corr y s - corr x s) :=
      sum_congr rfl (fun i hi => equal_change h (mem_filter.mp hi).2)
    _ = _ := by rw [sum_const,size]; simp

omit [Fintype H] [DecidableEq H] in
/-- A necessary inequality for any integral autocorrelation. -/
theorem mass (x : G → ℤ) :
    ∑ s, |corr x s| ≤ corr x 0 * corr x 0 := by
  let L := ∑ i, |x i|
  have small : L ≤ corr x 0 := by
    apply sum_le_sum
    intro i _
    rw [add_zero]
    by_cases hi : 0 ≤ x i
    · rw [abs_of_nonneg hi]
      rcases hi.eq_or_lt with a|a
      · simp [← a]
      · have u : (1:ℤ) ≤ x i := by omega
        nlinarith
    · rw [abs_of_neg (by omega : x i < 0)]
      nlinarith
  have nonneg : 0 ≤ L := sum_nonneg (fun _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ s, ∑ i, |x i * x (i+s)| :=
      sum_le_sum fun s _ => abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ s, |x i| * |x (i+s)| := by
      simp_rw [abs_mul]
      rw [sum_comm]
    _ = ∑ i, |x i| * L := by
      apply sum_congr rfl
      intro i _
      rw [← mul_sum]
      exact congrArg (fun t => |x i| * t)
        (Equiv.sum_comp (Equiv.addLeft i) (fun j => |x j|))
    _ = L * L := by rw [← sum_mul]
    _ ≤ _ := mul_le_mul small small nonneg (nonneg.trans small)

end Quotient

abbrev C := ZMod 333

/-- Two simultaneous changes are valid precisely when the length-37
equations are unchanged. The sums and alphabets are explicit hypotheses. -/
theorem lift {a b c d : C → ℤ} (h : IsPair a b)
    (sa : ColumnChange p37 a c) (sb : ColumnChange p37 b d)
    (sg : ∀ i, (c i = 1 ∨ c i = -1) ∧ (d i = 1 ∨ d i = -1))
    (sc : ∑ i, c i = 1) (sd : ∑ i, d i = 1) :
    IsPair c d ↔ ∀ r, corr (project p37 c) r + corr (project p37 d) r =
      corr (project p37 a) r + corr (project p37 b) r := by
  have size := fibers p37 onto37 9 (by simp [ZMod.card])
  constructor
  · intro q r
    exact (compression q p37 9 size r).trans (compression h p37 9 size r).symm
  · intro e
    refine ⟨sg,sc,sd,?_⟩
    intro s hs
    have u := scale sa size s
    have v := scale sb size s
    have z := h.2.2.2 s hs
    have k := e (p37 s)
    norm_num at u v
    linarith

/-- A difference constant on a column of signs is either zero or it
reverses all nine signs of a constant column. -/
theorem uniform {a c : C → ℤ} (u : ColumnChange p37 a c)
    (sa : ∀ i, a i=1 ∨ a i= -1) (sc : ∀ i, c i=1 ∨ c i= -1)
    (i : C) (d : a i ≠ c i) :
    ∀ j, p37 i = p37 j → a j = a i ∧ c j = -a i := by
  intro j h
  have e := u i j h
  have x := sa i
  have y := sc i
  have z := sa j
  have w := sc j
  omega

end Legendre.Completion
