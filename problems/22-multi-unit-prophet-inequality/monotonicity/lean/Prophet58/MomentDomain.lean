import Prophet58.MomentSound

/-! Every tested rectangle is used on its closed domain. Subdivision
keeps both sides of each boundary, including equality. -/
namespace Prophet58.Moment.Jet
noncomputable section

variable {i j m : ℕ} {d e : ℝ}

def inside (i m : ℕ) (d : ℝ) := (i:ℝ) ≤ m*d ∧ m*d ≤ i+1

theorem bisect (h : inside i m d) : inside (2*i) (2*m) d ∨ inside (2*i+1) (2*m) d := by
  unfold inside at *
  push_cast
  rcases le_total (2*m*d:ℝ) (2*i+1) with u|u
  · exact Or.inl ⟨by linarith only [h.1],u⟩
  exact Or.inr ⟨u,by linarith only [h.2]⟩

theorem possible (l : inside i m d) (r : inside j m e)
    (hl : 4*d*(d+e) ≤ 1) (hr : 4*e*(d+e) ≤ 1) :
    4*(i+j)*max i j ≤ m*m := by
  have a := add_le_add l.1 r.1
  have y := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (add_nonneg
    (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j))
  have b (w : ℕ) {x : ℝ} (hw : (w:ℝ) ≤ m*x) (hx : 4*x*(d+e) ≤ 1) :
      4*(i+j)*w ≤ m*m := by
    have e₁ := mul_le_mul_of_nonneg_left hw y
    have e₂ := mul_le_mul_of_nonneg_right a
      ((Nat.cast_nonneg _).trans hw)
    have e₃ := mul_le_mul_of_nonneg_right hx (sq_nonneg (m:ℝ))
    exact_mod_cast (show 4*((i:ℝ)+j)*w ≤ m*m by linarith only [e₁,e₂,e₃])
  rcases le_total i j with h|h
  · rw [max_eq_right h]
    exact b j r.1 hr
  rw [max_eq_left h]
  exact b i l.1 hl

def standard (i m : ℕ) (d : ℝ) := 2*m*d-(2*i+1)

theorem range (h : inside i m d) : |standard i m d| ≤ 1 := by
  unfold standard
  exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩

theorem coord (h : (2:ℤ)*m*(S/(2*(m:ℤ)))=S) (i : ℕ) (d : ℝ) :
    (S:ℝ)*d = (((2*(i:ℤ)+1)*(S/(2*(m:ℤ))):ℤ):ℝ)+
      ((S/(2*(m:ℤ)):ℤ):ℝ)*standard i m d := by
  let q := S/(2*(m:ℤ))
  have r : 2*(m:ℝ)*q=S := by exact_mod_cast h
  unfold standard
  rw [Int.cast_mul,Int.cast_add,Int.cast_mul]
  simp only [Int.cast_ofNat,Int.cast_one,Int.cast_natCast]
  unfold q at r
  linear_combination -d*r

theorem leaf (l : inside i m d) (r : inside j m e)
    (hl : 4*d*(d+e) ≤ 1) (hr : 4*e*(d+e) ≤ 1)
    (good : box i j m = true) : margin d e := by
  simp only [box,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at good
  rcases good with h|⟨t,test⟩
  · exact (not_lt.mpr (possible l r hl hr) h).elim
  let p : Square := ⟨standard i m d,standard j m e,range l,range r⟩
  refine sound (p := p) ?_ ?_ test
  · simp only [Fits,line,p,Int.cast_zero,zero_mul,add_zero,coord t i d,sub_self,abs_zero]
    exact le_rfl
  · simp only [Fits,line,p,Int.cast_zero,zero_mul,add_zero,coord t j e,sub_self,abs_zero]
    exact le_rfl

theorem rectangle (hl : 4*d*(d+e) ≤ 1) (hr : 4*e*(d+e) ≤ 1)
    {n : ℕ} (l : inside i m d) (r : inside j m e)
    (good : cover n i j m = true) : margin d e := by
  induction n generalizing i j m with
  | zero =>
    rw [cover] at good
    exact leaf l r hl hr good
  | succ n ih =>
    rw [cover,Bool.or_eq_true] at good
    rcases good with t|u
    · exact leaf l r hl hr t
    simp only [Bool.and_eq_true] at u
    obtain ⟨⟨⟨u00,u10⟩,u01⟩,u11⟩ := u
    rcases bisect l with a|a <;> rcases bisect r with b|b
    · exact ih a b u00
    · exact ih a b u01
    · exact ih a b u10
    · exact ih a b u11

theorem domain (good : cover 8 0 0 2 = true)
    (hd : 0 ≤ d) (he : 0 ≤ e) (du : d ≤ 1/2) (eu : e ≤ 1/2)
    (dl : d*(d+e) ≤ 1/4) (el : e*(d+e) ≤ 1/4) : margin d e := by
  have l : inside 0 2 d := by unfold inside;push_cast;constructor <;> linarith
  have r : inside 0 2 e := by unfold inside;push_cast;constructor <;> linarith
  exact rectangle (by linarith only [dl]) (by linarith only [el]) l r good

end
end Prophet58.Moment.Jet
