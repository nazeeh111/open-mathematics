import Prophet58.AffineSingle
import Prophet58.AffineTable

/-! Integer bounds imply inequalities for every line in the two
columns, including a possible occurrence of the current height
inside its own interpolation. -/
namespace Prophet58.Affine.Grid
noncomputable section

theorem Ppos : (0:ℝ) < P := by norm_num [P]
theorem Jpos : (0:ℝ) < J := by norm_num [J]
theorem Tpos : (0:ℝ) < T := by norm_num [T]
theorem Spos : (0:ℝ) < S := by norm_num [S]
theorem Tdef : (T:ℝ) = (P:ℝ)*J := by norm_num [P,J,T]

def column (R I row : ℕ) : Samples where
  atMost x c := ∃ i ≤ I, x=(i:ℝ)/R ∧ c=(read row i:ℝ)/S
  nn := by
    rintro x c ⟨i,_,_,rfl⟩
    exact div_nonneg (by positivity) Spos.le

variable {R I row n i : ℕ}

theorem line_at (l : Line (column R I row)) (hi : i ≤ I) :
    (S:ℝ)*l.eval ((i:ℝ)/R) ≤ read row i := by
  rw [mul_comm,← le_div_iff₀ Spos]
  exact l.valid ⟨i,hi,rfl,rfl⟩

theorem split (l : Line (column R I row)) (hr : 0 < R) (i r : ℕ)
    (h : T*i+r=n) :
    ((T:ℝ)*S)*l.eval (n/((R:ℝ)*T)) =
      ((T:ℝ)-r)*((S:ℝ)*l.eval (i/(R:ℝ)))+
        r*((S:ℝ)*l.eval (((i:ℝ)+1)/R)) := by
  have a : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have b := Tpos
  rw [← h]
  unfold Line.eval
  push_cast
  field_simp
  ring

theorem index_le (hu : n ≤ I*T) :
    n/T ≤ I ∧ (n%T ≠ 0 → n/T+1 ≤ I) := by
  have h := Nat.div_add_mod n T
  unfold T at *
  omega

theorem combine (l : Line (column R I row)) (hr : 0 < R) (hu : n ≤ I*T) :
    ((T:ℝ)*S)*l.eval (n/((R:ℝ)*T)) ≤ Data.interpolate row n := by
  have k : 0 < T := by decide
  have hmod := Nat.mod_lt n k
  obtain ⟨a,b⟩ := index_le hu
  have pos : 0 ≤ (T:ℝ)-↑(n%T) := sub_nonneg.mpr (Nat.cast_le.mpr hmod.le)
  rw [split l hr _ _ (Nat.div_add_mod n T),Data.interpolate]
  push_cast [Nat.cast_sub hmod.le]
  apply add_le_add (mul_le_mul_of_nonneg_left (line_at l a) pos)
  by_cases h : n%T = 0
  · simp [h]
  have f := line_at l (b h)
  rw [Nat.cast_succ] at f
  exact mul_le_mul_of_nonneg_left f (by positivity)

theorem clamped (l : Line (column R I row)) (hr : 0 < R) (hu : n ≤ I*T)
    {x : ℝ} (hx : x ≤ n/((R:ℝ)*T)) :
    ((T:ℝ)*S)*l.eval x ≤ Data.interpolate row n := by
  refine le_trans ?_ (combine l hr hu)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hx l.lo) le_rfl) (mul_pos Tpos Spos).le

theorem nonnegative_part (i j : ℕ) : (i:ℝ)-j ≤ ↑(i-j : ℕ) := by
  rcases le_total i j with h|h
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
  rw [Nat.cast_sub h]

theorem left_dist (hr : 0 < R) (i v : ℕ) :
    (i:ℝ)/R-v/(T:ℝ) ≤ ↑(i*T-R*v:ℕ)/((R:ℝ)*T) := by
  have h : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have p := Tpos
  have x := nonnegative_part (i*T) (R*v)
  rw [Nat.cast_mul,Nat.cast_mul] at x
  rw [le_div_iff₀ (mul_pos h p)]
  refine le_trans (le_of_eq ?_) x
  field_simp

theorem right_dist (hr : 0 < R) (i w : ℕ) :
    (i:ℝ)/R-1+w/(T:ℝ) ≤ ↑(i*T+R*w-R*T:ℕ)/((R:ℝ)*T) := by
  have h : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have p := Tpos
  have x := nonnegative_part (i*T+R*w) (R*T)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at x
  rw [le_div_iff₀ (mul_pos h p)]
  refine le_trans (le_of_eq ?_) x
  field_simp
  ring

end
end Prophet58.Affine.Grid
