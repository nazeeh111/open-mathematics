import CompassClosure

/-!
# The sixth round needs at least four colours

The obstruction consists of three diamonds in series closed by one edge.
Its four tips are known after five rounds. Coordinates below are relative
to the centre of the unit square. The proof uses only exact identities.
-/
noncomputable section
namespace PlaneSix.UnitCompass
open Complex

private def P (x y : ℝ) : ℂ := ⟨x+1/2,y+1/2⟩

private lemma distance_sq (x y u v : ℝ) :
    normSq (P x y - P u v) = (x-u)^2+(y-v)^2 := by
  simp only [normSq_apply, sub_re, sub_im, P]
  ring

private lemma cross {n : ℕ} {a b c d x y : ℝ} (ha : P a b ∈ stage n)
    (hc : P c d ∈ stage n) (ne : a ≠ c ∨ b ≠ d)
    (h₁ : (x-a)^2+(y-b)^2 = 1) (h₂ : (x-c)^2+(y-d)^2 = 1) :
    P x y ∈ stage (n+1) := by
  refine step ha hc ?_ (norm_one ((distance_sq ..).trans h₁))
    (norm_one ((distance_sq ..).trans h₂))
  intro eq
  apply ne.elim
  · exact fun hn => hn (add_right_cancel (show a+1/2=c+1/2 from congrArg Complex.re eq))
  · exact fun hn => hn (add_right_cancel (show b+1/2=d+1/2 from congrArg Complex.im eq))

private lemma corner (x y : ℝ) (hx : x^2=1/4) (hy : y^2=1/4) : P x y ∈ stage 1 := by
  have h₀ : P (-(1/2)) (-(1/2)) ∈ stage 0 := by
    rw [show P (-(1/2)) (-(1/2)) = 0 by apply Complex.ext <;> norm_num [P]]
    simp [stage]
  have h₁ : P (1/2) (1/2) ∈ stage 0 := by
    rw [show P (1/2) (1/2) = 1+I by apply Complex.ext <;> norm_num [P]]
    simp [stage]
  by_cases h : x=y
  · subst y
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (show x^2 = (1/2:ℝ)^2 by linarith)) with rfl | rfl
    · exact stage_mono (by decide : 0 ≤ 1) h₁
    · exact stage_mono (by decide : 0 ≤ 1) h₀
  · have sum : x+y=0 := (mul_eq_zero.mp (show (x-y)*(x+y)=0 by nlinarith)).resolve_left
      (sub_ne_zero.mpr h)
    exact cross h₀ h₁ (Or.inl (by norm_num)) (by nlinarith) (by nlinarith)

private lemma row {t r : ℝ} (hr : r^2=1/4) (ht : (t-r)^2=3/4) :
    P t 0 ∈ stage 2 :=
  cross (corner r (1/2) hr (by norm_num)) (corner r (-(1/2)) hr (by norm_num))
    (Or.inr (by norm_num)) (by nlinarith) (by nlinarith)

private lemma column {t r : ℝ} (hr : r^2=1/4) (ht : (t-r)^2=3/4) :
    P 0 t ∈ stage 2 :=
  cross (corner (1/2) r (by norm_num) hr) (corner (-(1/2)) r (by norm_num) hr)
    (Or.inl (by norm_num)) (by nlinarith) (by nlinarith)

set_option maxHeartbeats 900000 in
private lemma tips : ∃ w x y z : ℂ,
    w ∈ stage 5 ∧ x ∈ stage 5 ∧ y ∈ stage 5 ∧ z ∈ stage 5 ∧
    normSq (w-x)=3 ∧ normSq (x-y)=3 ∧ normSq (y-z)=3 ∧ ‖w-z‖=1 := by
  let a : ℝ := (√3-1)/2
  let b : ℝ := (√3+1)/2
  let c : ℝ := √(√3/2)
  let f : ℝ := √(2-√3/2)
  let d := (f-c)/2
  have r1 : 1 < (√3 : ℝ) := by nlinarith [three_sq, Real.sqrt_nonneg (3:ℝ)]
  have r2 : (√3 : ℝ) < 2 := by nlinarith [three_sq]
  have cs : c^2 = √3/2 := Real.sq_sqrt (by linarith)
  have fs : f^2 = 2-√3/2 := Real.sq_sqrt (by linarith)
  have cp : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have dp : 0 < d := by
    have fn : 0 ≤ f := Real.sqrt_nonneg _
    dsimp [d]
    nlinarith only [fn, cp, cs, fs, r2]
  have asq : a^2 = 1-√3/2 := by dsimp [a]; linear_combination three_sq / 4
  have bsq : b^2 = 1+√3/2 := by dsimp [b]; linear_combination three_sq / 4
  have ap : 0 < a := by dsimp [a]; linarith
  have s : (a-(-(1/2)))^2 = 3/4 := by dsimp [a]; linear_combination three_sq / 4
  have t : (-a-1/2)^2 = 3/4 := by linear_combination s
  have h : P (-a) 0 ∈ stage 2 := row (by norm_num) t
  have j : P b 0 ∈ stage 2 :=
    row (r:=1/2) (by norm_num) (by dsimp [b]; linear_combination three_sq / 4)
  have k : P (-b) 0 ∈ stage 2 :=
    row (r:=-(1/2)) (by norm_num) (by dsimp [b]; linear_combination three_sq / 4)
  have ac : a^2+c^2 = 1 := by linear_combination asq + cs
  have r : P 0 (-c) ∈ stage 3 :=
    cross h (row (by norm_num) s) (Or.inl (by linarith only [ap])) (by linear_combination ac) (by linear_combination ac)
  have ax : P 0 (-a) ∈ stage 2 := column (by norm_num) t
  have ay : P 0 a ∈ stage 2 := column (by norm_num) s
  have u : P (-c) 0 ∈ stage 3 :=
    cross ax ay (Or.inr (by linarith only [ap])) (by linear_combination ac) (by linear_combination ac)
  have v : P c 0 ∈ stage 3 :=
    cross ax ay (Or.inr (by linarith only [ap])) (by linear_combination ac) (by linear_combination ac)
  have dc : d^2+(d+c)^2 = 1 := by dsimp [d]; linear_combination (fs + cs) / 2
  have df : d^2+(d-f)^2 = 1 := by dsimp [d]; linear_combination (fs + cs) / 2
  have p : P d d ∈ stage 4 :=
    cross u r (Or.inl (by linarith only [cp])) (by linear_combination dc) (by linear_combination dc)
  have q : P (-d) d ∈ stage 4 :=
    cross v r (Or.inl (by linarith only [cp])) (by linear_combination dc) (by linear_combination dc)
  have top : P 0 f ∈ stage 5 :=
    cross p q (Or.inl (by linarith only [dp])) (by linear_combination df) (by linear_combination df)
  have up := stage_mono (by decide : 2 ≤ 5)
  refine ⟨_,_,_,_,up h,up j,top,up k, ?_, ?_, ?_, norm_one ?_⟩
  · rw [distance_sq]
    dsimp [a,b]
    linear_combination three_sq
  · rw [distance_sq]
    linear_combination bsq + fs
  · rw [distance_sq]
    linear_combination bsq + fs
  · rw [distance_sq]
    dsimp [a,b]
    ring

private lemma third_label : ∀ j k u v : Fin 3,
    j ≠ k → u ≠ j → u ≠ k → v ≠ j → v ≠ k → u=v := by decide

private lemma diamond {n : ℕ} (c : ℂ → Fin 3)
    (proper : ∀ x ∈ stage (n+1), ∀ y ∈ stage (n+1), ‖x-y‖=1 → c x ≠ c y)
    {a b : ℂ} (ha : a ∈ stage n) (hb : b ∈ stage n) (len : normSq (a-b)=3) :
    c a=c b := by
  have nz : a-b ≠ 0 := normSq_pos.mp (by linarith)
  obtain ⟨p,q,up,uq,h⟩ := split_unit (a-b) nz (by linarith)
  have hp : normSq p=1 := by rw [normSq_eq_norm_sq, up, one_pow]
  have hq : normSq q=1 := by rw [normSq_eq_norm_sq, uq, one_pow]
  rw [← h,normSq_add,hp,hq] at len
  have pq : ‖p-q‖=1 := by
    apply norm_one
    rw [normSq_sub,hp,hq]
    linarith
  have pa : ‖b+p-a‖=1 := by rw [show b+p-a = -q by linear_combination h, norm_neg, uq]
  have qa : ‖b+q-a‖=1 := by rw [show b+q-a = -p by linear_combination h, norm_neg, up]
  have pb : ‖b+p-b‖=1 := by rw [add_sub_cancel_left, up]
  have qb : ‖b+q-b‖=1 := by rw [add_sub_cancel_left, uq]
  have np := step ha hb (sub_ne_zero.mp nz) pa pb
  have nq := step ha hb (sub_ne_zero.mp nz) qa qb
  have ph := stage_mono (Nat.le_succ n)
  exact third_label _ _ _ _
    (proper _ np _ nq (by rw [add_sub_add_left_eq_sub, pq]))
    (proper _ np a (ph ha) pa).symm (proper _ nq a (ph ha) qa).symm
    (proper _ np b (ph hb) pb).symm (proper _ nq b (ph hb) qb).symm

/-- No assignment of three labels to the sixth finite set separates all its unit pairs. -/
theorem sixth (c : ↥(stage 6) → Fin 3) :
    ∃ x y : ↥(stage 6), ‖x.val-y.val‖=1 ∧ c x=c y := by
  classical
  let f (z : ℂ) := if h : z ∈ stage 6 then c ⟨z,h⟩ else 0
  by_contra! no
  have h : ∀ x ∈ stage 6, ∀ y ∈ stage 6, ‖x-y‖=1 → f x ≠ f y := by
    intro x hx y hy xy
    simpa [f,hx,hy] using no ⟨x,hx⟩ ⟨y,hy⟩ xy
  obtain ⟨w,x,y,z,hw,hx,hy,hz,a,b,d,e⟩ := tips
  exact h w (stage_mono (by decide : 5 ≤ 6) hw) z (stage_mono (by decide : 5 ≤ 6) hz) e
    ((diamond (n:=5) f h hw hx a).trans ((diamond (n:=5) f h hx hy b).trans (diamond (n:=5) f h hy hz d)))

#print axioms sixth
end PlaneSix.UnitCompass
