import Comparison.LineStart

/-!
A broken line in pass time is enough, even when a pass crosses a
knot. The increase in the scalar correction pays for that difference.
All horizons share the comparison line at each of its time knots.
-/
namespace Prophet58.Encounter
open Set MeasureTheory IID
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 6400

def Panels (L j : ℕ) (K P s μ t : ℝ) (W H : ℝ → ℝ) :=
  ∀ y ∈ Icc (0:ℝ) 1, ∃ u v r : ℝ,
    Bill L j t (1/P) K P s μ u v y W H ∧ End L t s u r y W

variable {L j k m : ℕ} {K P M s μ t r a c d : ℝ}
  {U V W H F : ℝ → ℝ}

theorem Panels.interpolate {p : ℝ} (pl : 0 ≤ p) (pr : p ≤ 1)
    (e : Panels L j K P s μ t U H) (f : Panels L j K P s μ r V F) :
    Panels L j K P s μ (mix p t r) (fun x => mix p (U x) (V x))
      (fun x => mix p (H x) (F x)) := by
  intro y h
  obtain ⟨_,_,_,a,b⟩ := e y h
  obtain ⟨_,_,_,c,g⟩ := f y h
  exact ⟨_,_,_,Bill.time pl pr a c,End.time pl pr b g⟩

theorem Panels.use (e : Panels L j K P s μ t U H)
    (Pp : 0 < P) (p : P ≤ M) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) (c : ℝ) :
    ∃ u v, Bill L j t (1/M) K M s μ u v y (fun x => U x+c) H := by
  obtain ⟨u,_,_,f,g⟩ := e y hy
  obtain ⟨v,h⟩ := f.unbounded g Pp p (mul_div_cancel₀ _ Pp.ne')
  exact ⟨u,v,h.shift⟩

/-- The change in W over a panel equals its length times the given
slope. A may be the sum of upper bounds on the upward slope jumps. -/
def secant (U A : ℝ → ℝ) (H : ℝ) (r t : ℝ) :=
  (t-r)*(H-A t+A r) ≤ U t-U r

theorem secant.join {U A : ℝ → ℝ} {B D : ℝ}
    (l : r ≤ t) (f : secant U A B r t) (g : secant U A D t a)
    (h : B-A t ≥ D-A a) (q : A r ≤ A t) (p : t ≤ a) :
    secant U A D r a := by
  unfold secant at *
  linarith only [f,g,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr p)]

theorem secant.pay {U A : ℝ → ℝ} {B : ℝ} (e : secant U A B r t)
    (p : 0 < P) (lo : P ≤ M) (dt : M*(t-r)=1) (c : A r ≤ A t) :
    B ≤ M*((U t+A t/P)-(U r+A r/P)) := by
  have mp := p.trans_le lo
  unfold secant at e
  have g := mul_le_mul_of_nonneg_left e mp.le
  change M*((t-r)*(B-A t+A r)) ≤ M*(U t-U r) at g
  rw [← mul_assoc,dt,one_mul] at g
  have h := mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr c)
  have h₀ : P * (U t+A t/P-(U r+A r/P)) = P*(U t-U r) + (A t-A r) := by
    rw [mul_sub,mul_add,mul_add,mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']
    ring
  apply le_of_mul_le_mul_left _ p
  rw [mul_left_comm P M,h₀]
  linarith only [h,mul_le_mul_of_nonneg_left g p.le]

structure Timeline (L j : ℕ) (K P s μ C T : ℝ)
    (W H : ℝ → ℝ → ℝ) (A : ℝ → ℝ) : Prop where
  pos : 0 < P
  size : 0 < s
  lp : 0 < L
  lower : (L:ℝ) ≤ P
  free : 0 ≤ μ
  cp : 0 ≤ C
  cap : C ≤ P*s
  t0 : 0 ≤ T
  fee : ∀ x : ℝ, 0 ≤ x → x*K*s ≤ C+μ*x^(j+1)
  base : ∀ t, 0 ≤ W t 0
  credit : ∀ t, 0 ≤ A t
  order : MonotoneOn A (Icc (0:ℝ) 1)
  first : ∀ t ∈ Icc (0:ℝ) T, W t=(fun z => C*t*z) ∧ H t=(fun z => C*z)
  slope : ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc r 1, ∀ z ∈ Icc (0:ℝ) 1,
    secant (fun q => W q z) A (H t z) r t
  later : ∀ t ∈ Ioc T 1, Panels L j K P s μ t (W t) (H t)

def atTime (W : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (P : ℝ) (m b : ℕ) (x : ℝ) :=
  W (b/((m:ℝ)+2)) x + A (b/((m:ℝ)+2))/P

variable {C T : ℝ} {G J : ℝ → ℝ → ℝ} {A : ℝ → ℝ}

theorem Timeline.cover (e : Timeline L j (k+1) P s μ C T G J A)
    (l : P ≤ (m:ℝ)+2) :
    Coverage k m j s μ (atTime G A P m) := by
  have mp : 0 < (m:ℝ)+2 := by positivity
  refine ⟨e.size,fun b => add_nonneg (e.base _) (div_nonneg (e.credit _) e.pos.le),?_,?_⟩
  · have f := (e.first 0 ⟨le_rfl,e.t0⟩).1
    simp only [atTime,Nat.cast_zero,zero_div,f,mul_zero,zero_mul,zero_add]
    exact div_nonneg (e.credit _) e.pos.le
  intro b hb y hy
  let t := ((b:ℝ)+1)/((m:ℝ)+2)
  let r := (b:ℝ)/((m:ℝ)+2)
  have e₀ : ((m:ℝ)+2)*t=b+1 := mul_div_cancel₀ _ mp.ne'
  have e₁ : ((m:ℝ)+2)*r=b := mul_div_cancel₀ _ mp.ne'
  have d : ((m:ℝ)+2)*(t-r)=1 := by rw [mul_sub,e₀,e₁];ring
  have h : 1/((m:ℝ)+2) ≤ t :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) b]) mp.le
  have t0 : 0 ≤ t := (by positivity : 0 ≤ 1/((m:ℝ)+2)).trans h
  have t1 : t ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast (show b+1 ≤ m+2 by omega))
  have rt : r ≤ t := div_le_div_of_nonneg_right (by linarith) mp.le
  have ri : r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) mp.le, rt.trans t1⟩
  have price : ∃ u v, Bill L j t (1/((m:ℝ)+2)) (k+1) (m+2) s μ u v y
      (fun x => G t x + A t/P) (J t) := by
    rcases le_or_gt t T with f|f
    · obtain ⟨a,b⟩ := e.first t ⟨t0,f⟩
      rw [a,b]
      obtain ⟨u,v,i⟩ := initial L j (by positivity : 0 < (k:ℝ)+1) mp e.size e.cp
        (e.cap.trans (mul_le_mul_of_nonneg_right l e.size.le)) e.free e.fee
        (mul_div_cancel₀ _ mp.ne') (by positivity) h t1 hy.2
      exact ⟨u,v,i.shift⟩
    exact (e.later t ⟨f,t1⟩).use e.pos l y hy (A t/P)
  obtain ⟨u,v,f⟩ := price
  refine ⟨L,t,_,u,v,J t,e.lp,?_,mul_div_cancel₀ 1 mp.ne',e₀,?_,?_⟩
  · exact_mod_cast e.lower.trans l
  · intro z hz
    simp only [atTime,Nat.cast_succ]
    exact (e.slope r ri t ⟨rt,t1⟩ z ⟨hy.1.trans hz.1,hz.2⟩).pay
      e.pos l d (e.order ri ⟨t0,t1⟩ rt)
  have eq : atTime G A P m (b+1) = fun x => G t x+A t/P := by
    funext x
    simp only [atTime,Nat.cast_succ,t]
  rw [eq]
  exact f

#print axioms Timeline.cover
end
end Prophet58.Encounter
