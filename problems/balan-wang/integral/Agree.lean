import ProjectionBase

/-! A discrete collision bound with the quadratic kernel.
The only pointwise input will be that bins have integer spacing. -/
namespace CriticalFrames.Agreement
open Finset
noncomputable section

def first (T x : ℝ) := T^2*x-x^3/3
def second (T x : ℝ) := T^4*x-2*T^2*x^3/3+x^5/5
def clipped (T x : ℝ) := second T (max (-T) (min T x))

theorem square (T x y a b : ℝ) (h : x ≤ y) :
    2*a*b*(first T y-first T x) ≤ (y-x)*a^2+b^2*(second T y-second T x) := by
  let u := (y+x)/2
  let d := (y-x)/2
  have nonneg : 0 ≤ (y-x)*((a-b*(T^2-u^2-d^2/3))^2+
      (4/3:ℝ)*(b*u*d)^2+(4/45:ℝ)*(b*d^2)^2) := by
    have : 0 ≤ y-x := sub_nonneg.mpr h
    positivity
  apply sub_nonneg.mp
  convert nonneg using 1
  unfold first second u d
  ring

theorem increasing (T x y : ℝ) (h : x ≤ y) : second T x ≤ second T y := by
  have k := square T x y 0 1 h
  linarith

theorem outside (T x y : ℝ) (hT : 0 < T) (h : x ≤ y)
    (ho : y ≤ -T ∨ T ≤ x) : first T y ≤ first T x := by
  have e : 0 ≤ (y^2+x*y+x^2)/3-T^2 := by
    rcases ho with h1|h1
    · have a := mul_nonneg (show 0 ≤ -y-T by linarith) (show 0 ≤ -y+T by linarith)
      have b := mul_nonneg (show 0 ≤ -x-T by linarith) (show 0 ≤ -x+T by linarith)
      have c := mul_le_mul_of_nonneg_left h (show 0 ≤ -y by linarith)
      nlinarith only [a,b,c]
    · have a := mul_nonneg (show 0 ≤ y-T by linarith) (show 0 ≤ y+T by linarith)
      have b := mul_nonneg (show 0 ≤ x-T by linarith) (show 0 ≤ x+T by linarith)
      have c := mul_le_mul_of_nonneg_left h (show 0 ≤ x by linarith)
      nlinarith only [a,b,c]
  have z := mul_nonneg (sub_nonneg.mpr h) e
  unfold first
  linarith only [z]

theorem clamp_step (T x y a b : ℝ) (hT : 0 < T) (h : x ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*a*b*(first T y-first T x) ≤ (y-x)*a^2+b^2*(clipped T y-clipped T x) := by
  let f (t : ℝ) := max (-T) (min T t)
  have ht : -T ≤ T := by linarith
  have mono : f x ≤ f y := max_le_max_left _ (min_le_min_left _ h)
  have s : f y-f x ≤ y-x := by
    unfold f
    rcases le_total T x with h1|h1
    · rw [min_eq_left h1, min_eq_left (h1.trans h)]
      linarith
    · rw [min_eq_right h1]
      rcases le_total T y with h2|h2
      · rw [min_eq_left h2,max_eq_right ht]
        linarith [le_max_right (-T) x]
      · rw [min_eq_right h2]
        rcases le_total (-T) y with h3|h3
        · rw [max_eq_right h3]
          linarith [le_max_right (-T) x]
        · rw [max_eq_left h3,max_eq_left (h.trans h3)]
          linarith
  have r : first T y - first T x ≤ first T (f y) - first T (f x) := by
    by_cases o : y ≤ -T ∨ T ≤ x
    · have e : f y=f x := by
        unfold f
        rcases o with t|t
        · rw [min_eq_right (h.trans (t.trans ht)),min_eq_right (t.trans ht),
              max_eq_left (h.trans t),max_eq_left t]
        · rw [min_eq_left t,min_eq_left (t.trans h)]
      rw [e,sub_self]
      exact sub_nonpos.mpr (outside T x y hT h o)
    · push_neg at o
      have xp : first T (f x) ≤ first T x := by
        unfold f
        rw [min_eq_right o.2.le]
        rcases le_total x (-T) with h₁|h₁
        · rw [max_eq_left h₁]; exact outside T x (-T) hT h₁ (.inl le_rfl)
        · rw [max_eq_right h₁]
      have yp : first T y ≤ first T (f y) := by
        unfold f
        rw [max_eq_right (le_min ht o.1.le)]
        rcases le_total y T with h₂|h₂
        · rw [min_eq_right h₂]
        · rw [min_eq_left h₂]; exact outside T T y hT h₂ (.inr le_rfl)
      exact sub_le_sub yp xp
  exact (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 2*a*b)).trans
    ((square T _ _ a b mono).trans
      (add_le_add (mul_le_mul_of_nonneg_right s (sq_nonneg _)) le_rfl))

theorem bin (T x a b : ℝ) (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*a*b*(T^2-((x+1/2)^2+1/12)) ≤
      a^2 + b^2*(clipped T (x+1)-clipped T x) := by
  have h := clamp_step T x (x+1) a b hT (by linarith) ha hb
  unfold first at h
  linarith only [h]

theorem mass (T x y : ℝ) (hT : 0 < T) :
    clipped T y-clipped T x ≤ 16*T^5/15 := by
  have l := increasing T _ _ (le_max_left (-T) (min T x))
  have u := increasing T _ _ (max_le (show -T ≤ T by linarith) (min_le_left T y))
  unfold clipped second at *
  linarith only [l,u]

theorem row (K : ℕ) (x T b : ℝ) (p : ℕ → ℝ)
    (hT : 0 < T) (hb : 0 ≤ b) (hp : ∀ j, 0 ≤ p j) :
    2*b*(T^2*(∑ j ∈ range K,p j)-
     ∑ j ∈ range K,p j*((x+j+1/2)^2+1/12)) ≤
     (∑ j ∈ range K,(p j)^2)+b^2*(16*T^5/15) := by
  have hi (j : ℕ) : 2*b*(T^2*p j-p j*((x+j+1/2)^2+1/12)) ≤
      (p j)^2+b^2*(clipped T (x+(↑(j+1):ℝ))-clipped T (x+j)) := by
    push_cast
    rw [← add_assoc x (j:ℝ)]
    linarith only [bin T (x+j) (p j) b hT (hp j) hb]
  have h := sum_le_sum (s:=range K) (fun j _ => hi j)
  have tel := sum_range_sub (fun j : ℕ => clipped T (x+j)) K
  simp only [Nat.cast_zero, add_zero] at tel
  rw [←mul_sum,sum_sub_distrib,←mul_sum,sum_add_distrib,←mul_sum,tel] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mass _ _ _ hT) (sq_nonneg _)))

variable {ι ν : Type*} [Fintype ι] [Fintype ν]
def count (X : ι → ν → ℕ) (i : ν) (k : ℕ) : ℝ :=
  ∑ u, if X u i=k then 1 else 0

omit [Fintype ν] in
theorem weighted (X : ι → ν → ℕ) (K : ℕ) (hK : ∀ u i, X u i < K)
    (i : ν) (f : ℕ → ℝ) :
    (∑ k ∈ range K,count X i k*f k) = ∑ u,f (X u i) := by
  simp only [count,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro u _
  simp [ite_mul,hK u i]

theorem pairs (X : ι → ν → ℕ) (K : ℕ) (hK : ∀ u i, X u i < K) (r : ℝ)
    (he : ∀ u v, u ≠ v → (∑ i : ν, if X v i=X u i then (1:ℝ) else 0) ≤ r-1) :
    (∑ i, ∑ k ∈ range K,(count X i k)^2) ≤
      (Fintype.card ι:ℝ)*((r-1)*Fintype.card ι+(Fintype.card ν-r+1)) := by
  classical
  have f (i : ν) : (∑ k ∈ range K,(count X i k)^2) =
       ∑ u,∑ v, if X v i=X u i then (1:ℝ) else 0 := by
    simp only [pow_two]
    exact weighted X K hK i (count X i)
  have g (u v : ι) : (∑ i : ν, if X v i=X u i then (1:ℝ) else 0) ≤
       (r-1)+(if u=v then (Fintype.card ν:ℝ)-r+1 else 0) := by
    by_cases h : u=v
    · subst v
      simp
    · simp only [if_neg h,add_zero]
      exact he u v h
  simp_rw [f]
  rw [sum_comm]
  have f1 (u : ι) :
      (∑ i,∑ v,if X v i=X u i then (1:ℝ) else 0) ≤
        (r-1)*Fintype.card ι+(Fintype.card ν-r+1) := by
    rw [sum_comm]
    have h := sum_le_sum (s:=univ) (fun v _ => g u v)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
    simpa [mul_comm] using h
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun u _ => f1 u)

theorem simplify_score (n m r T b : ℝ) (ht : 0<T)
    (e1 : 5*r*T=3*n) (e2 : 4*b*T^3=3*m) :
    r*m^2 = 2*b*(T^2*(n*m)-n*m*T^2/5)-n*(b^2*(16*T^5/15)) := by
  apply mul_left_cancel₀ ht.ne'
  have y := congrArg (fun x : ℝ => x*m^2/5) e1
  have z := congrArg (fun x : ℝ => x*n*m/5) e2
  have w := congrArg (fun x : ℝ => x*n*b*T^3*(4/15)) e2
  dsimp only at y z w
  linarith only [y,z,w]

theorem agreement [Nonempty ι] (X : ι → ν → ℕ) (K : ℕ) (hK : ∀ u i, X u i < K)
    (z : ν → ℝ) (r T b : ℝ) (ht : 0<T) (hb : 0 ≤ b)
    (e1 : 5*r*T=3*Fintype.card ν) (e2 : 4*b*T^3=3*Fintype.card ι)
    (he : ∀ u v, u ≠ v → (∑ i : ν, if X v i=X u i then (1:ℝ) else 0) ≤ r-1)
    (ball : ∀ u, (∑ i,(↑(X u i)-z i)^2) ≤ (Fintype.card ν:ℝ)*(T^2/5-1/12)) :
    (Fintype.card ι:ℝ) ≤ Fintype.card ν-r+1 := by
  let m : ℝ := Fintype.card ι
  let n : ℝ := Fintype.card ν
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hl (i : ν) :
      2*b*(T^2*m-(∑ u,((↑(X u i)-z i)^2+1/12))) ≤
        (∑ j ∈ range K,(count X i j)^2)+b^2*(16*T^5/15) := by
    have nn (j : ℕ) : 0 ≤ count X i j := sum_nonneg (fun _ _ => by split <;> norm_num)
    have a := row K (-z i-1/2) T b (count X i) ht hb nn
    have eq : (∑ j ∈ range K,count X i j) = m := by
      simpa [m] using weighted X K hK i (fun _ => 1)
    rw [eq,weighted X K hK i] at a
    have id (u : ι) : -z i-1/2+(X u i:ℝ)+1/2=(X u i:ℝ)-z i := by ring
    simp only [id] at a
    exact a
  have h := sum_le_sum (s:=univ) (fun i _ => hl i)
  rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_comm,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  have ba (u : ι) : (∑ i, ((↑(X u i)-z i)^2+1/12)) ≤ n*T^2/5 := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    unfold n
    linarith only [ball u]
  have ba' := sum_le_sum (s:=univ) (fun u _ => ba u)
  rw [sum_const,card_univ,nsmul_eq_mul] at ba'
  have p := mul_le_mul_of_nonneg_left ba' (show 0 ≤ 2*b by linarith)
  have hq := simplify_score n m r T b ht e1 e2
  have ub := pairs X K hK r he
  apply le_of_mul_le_mul_left _ hm
  unfold m n at *
  linarith only [hq,h,ub,p]

/-- A finite word version of the translated ball bound. For integer
lattice samples the common origin in each coordinate can be shifted so
all symbols are nonnegative. The center z is arbitrary. -/
theorem inside_ball [Nonempty ι] [Nonempty ν] (X : ι → ν → ℕ)
    (z : ν → ℝ) (r : ℝ) (hr : 0 < r)
    (he : ∀ u v, u ≠ v → (∑ i : ν, if X v i=X u i then (1:ℝ) else 0) ≤ r-1)
    (ball : ∀ u, (∑ i,(↑(X u i)-z i)^2) ≤
      (Fintype.card ν:ℝ)*((9/125:ℝ)*((Fintype.card ν:ℝ)/r)^2-1/12)) :
    (Fintype.card ι:ℝ) ≤ Fintype.card ν-r+1 := by
  let n : ℝ := Fintype.card ν
  let m : ℝ := Fintype.card ι
  let T := (3/5:ℝ)*(n/r)
  let b := 3*m/(4*T^3)
  let K := (∑ u, ∑ i, X u i)+1
  have hK (u : ι) (i : ν) : X u i < K := by
    apply Nat.lt_succ_of_le
    exact le_trans (single_le_sum (f:=X u) (fun j _ => Nat.zero_le _) (mem_univ i))
      (single_le_sum (f:=fun v => ∑ j, X v j) (fun v _ => Nat.zero_le _) (mem_univ u))
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have ht : 0 < T := by unfold T; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have e1 : 5*r*T = 3*n := by
    unfold T
    rw [show 5*r*((3/5:ℝ)*(n/r))=3*((n/r)*r) by ring, div_mul_cancel₀ _ hr.ne']
  have e2 : 4*b*T^3 = 3*m := by
    rw [show 4*b*T^3=b*(4*T^3) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  refine agreement X K hK z r T b ht hb e1 e2 he ?_
  intro u
  rw [show T^2/5 = (9/125:ℝ)*((Fintype.card ν:ℝ)/r)^2 by unfold T n; ring]
  exact ball u

end
end CriticalFrames.Agreement
#print axioms CriticalFrames.Agreement.square
#print axioms CriticalFrames.Agreement.increasing
#print axioms CriticalFrames.Agreement.outside
#print axioms CriticalFrames.Agreement.clamp_step
#print axioms CriticalFrames.Agreement.bin
#print axioms CriticalFrames.Agreement.mass
#print axioms CriticalFrames.Agreement.row
#print axioms CriticalFrames.Agreement.weighted
#print axioms CriticalFrames.Agreement.pairs
#print axioms CriticalFrames.Agreement.simplify_score
#print axioms CriticalFrames.Agreement.agreement
#print axioms CriticalFrames.Agreement.inside_ball
