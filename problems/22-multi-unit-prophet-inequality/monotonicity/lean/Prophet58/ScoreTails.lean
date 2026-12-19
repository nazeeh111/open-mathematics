import Prophet58.ScoreBound

/-! Tail control for the maximizing integrated reward. A second
Bellman comparison replaces the path count of unused slots. -/

namespace Prophet58.Score
noncomputable section
open Threshold Set
set_option maxHeartbeats 3000000

variable {k m n j : ℕ} {x y z q K : ℝ} {f : ℝ → ℝ}

theorem chord (A : Maximizer k m) (l : q ≤ x) (r : x ≤ z) :
    (z-q)*A.f x ≥ (z-x)*A.f q + (x-q)*A.f z := by
  let w := fun t => (z-q)*A.f t - (z-t)*A.f q - (t-q)*A.f z
  have cw : Continuous w := by
    have c := A.cont
    unfold w
    fun_prop
  have mid (u v t : ℝ) (e : u+t=2*v) : w u + w t ≤ 2*w v := by
    have a := mul_le_mul_of_nonneg_left (A.concave u v t e) (sub_nonneg.mpr (l.trans r))
    have b := congrArg (fun s => s*A.f q) e
    have d := congrArg (fun s => s*A.f z) e
    unfold w
    dsimp only at b d
    linarith only [a,b,d]
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (l.trans r)) cw.continuousOn
  have l0 : w q = 0 := by unfold w;ring
  have r0 : w z = 0 := by unfold w;ring
  have p : 0 ≤ w t := by
    rcases le_total (2*t) (q+z) with e|e
    · have u : 2*t-q ∈ Icc q z :=
        ⟨by linarith only [ht.1],by linarith only [e]⟩
      have a : w t ≤ w (2*t-q) := h u
      linarith only [a,l0,mid q t (2*t-q) (by ring)]
    · have u : 2*t-z ∈ Icc q z :=
        ⟨by linarith only [e],by linarith only [ht.2]⟩
      have a : w t ≤ w (2*t-z) := h u
      linarith only [a,r0,mid (2*t-z) t z (by ring)]
  have a : 0 ≤ w x := p.trans (h ⟨l,r⟩)
  unfold w at a
  linarith only [a]

theorem from_zero (A : Maximizer k m) (l : 0 ≤ x) (r : x ≤ z) :
    x * A.f z ≤ z * A.f x := by
  linarith only [chord A l r,mul_nonneg (sub_nonneg.mpr r) A.nn]

theorem Good.concave_price (h : Good f) (i : ℕ) :
    ∀ b, price f i (b+1) ≤ price f i b := by
  induction i with
  | zero => intro b; simp [price,time_zero]
  | succ t ih =>
    intro b
    exact (band h (ih b)).2.trans (h.rising _ _)

theorem Good.fee (h : Good f) (n j : ℕ) :
    ((j:ℝ)+1)*price f n j ≤ n*f 1 := by
  have ub : dp f n (j+1) ≤ n*f 1 := by
    induction n with
    | zero => simp [time_zero]
    | succ i ih =>
      have a := (h.bounds i (j+1)).2
      unfold gain at a
      rw [Nat.cast_succ]
      linarith only [a,ih]
  suffices a : ((j:ℝ)+1)*price f n j ≤ dp f n (j+1) from a.trans ub
  clear ub
  induction j with
  | zero => simp [price,slot_zero]
  | succ b ih =>
    have e := mul_le_mul_of_nonneg_left (h.concave_price n b)
      (show 0 ≤ (b:ℝ)+1 by positivity)
    rw [Nat.cast_succ]
    unfold price at e ih ⊢
    linarith only [ih,e]

def offer (f : ℝ → ℝ) (x i b z : ℝ) :=
  b*(f z-f x)-i*f 1*(z-x)

def potential (f : ℝ → ℝ) (x i b : ℝ) :=
  sSup (offer f x i b '' Icc x 1)

theorem realizes (cf : Continuous f) (hx : x ≤ 1) (i b : ℝ) :
    ∃ z ∈ Icc x 1, potential f x i b = offer f x i b z ∧
      ∀ u ∈ Icc x 1, offer f x i b u ≤ potential f x i b := by
  have c : Continuous (offer f x i b) := by unfold offer;fun_prop
  obtain ⟨z,hz,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx) c.continuousOn
  have u : IsGreatest (offer f x i b '' Icc x 1) (offer f x i b z) := by
    refine ⟨mem_image_of_mem _ hz,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact h ht
  have e : potential f x i b = offer f x i b z := u.csSup_eq
  exact ⟨z,hz,e,fun t ht => (h ht).trans_eq e.symm⟩

theorem pot_ge (cf : Continuous f) (hz : z ∈ Icc x 1) (i b : ℝ) :
    offer f x i b z ≤ potential f x i b :=
  (realizes cf (hz.1.trans hz.2) i b).choose_spec.2.2 _ hz

theorem pot_nn (cf : Continuous f) (hx : x ≤ 1) (i b : ℝ) :
    0 ≤ potential f x i b := by
  simpa [offer] using pot_ge cf (show x ∈ Icc x 1 from ⟨le_rfl,hx⟩) i b

theorem pot_inc (A : Maximizer k m) (hx : x ≤ 1) (i b : ℝ) :
    potential A.f x i b ≤ potential A.f x i (b+1) := by
  obtain ⟨z,hz,e,_⟩ := realizes A.cont hx i b
  rw [e]
  apply le_trans _ (pot_ge A.cont hz i (b+1))
  unfold offer
  linarith only [A.mono hz.1]

theorem start_zero (A : Maximizer k m) {N : ℝ} (hx : x ∈ Ioc (0:ℝ) 1)
    (hk : 0 ≤ K) (hs : K ≤ N*x) : potential A.f x N K ≤ 0 := by
  obtain ⟨z,hz,e,_⟩ := realizes A.cont hx.2 N K
  have a : x*(A.f z-A.f x) ≤ A.f 1*(z-x) := by
    linarith only [from_zero A hx.1.le hz.1,
      mul_le_mul_of_nonneg_left (A.mono hx.2) (sub_nonneg.mpr hz.1)]
  rw [e,offer]
  apply le_of_mul_le_mul_left _ hx.1
  have p := A.nn.trans (A.mono zero_le_one)
  linarith only [mul_le_mul_of_nonneg_left a hk,
    mul_le_mul_of_nonneg_right hs (mul_nonneg p (sub_nonneg.mpr hz.1))]

theorem chord_slope (A : Maximizer k m) {d e : ℝ}
    (hq : q ≤ x) (hz : x ≤ z) (he : 0 ≤ e) (h : A.f z-A.f q ≤ d*(z-q)+e) :
    A.f z-A.f x ≤ d*(z-x)+e := by
  rcases eq_or_lt_of_le (hq.trans hz) with a|a
  · have : x = z := by linarith only [a,hq,hz]
    rw [this]
    linarith only [he]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr a)
    linarith only [chord A hq hz,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hz),
      mul_nonneg he (sub_nonneg.mpr hq)]

theorem one_step (A : Maximizer k m) (h : Good A.f) (hx : x ∈ unit)
    (hq : q ∈ unit) (n j : ℕ) {e : ℝ}
    (he : e = dp A.f (n+1) (j+1) - A.f q - mix q (dp A.f n j) (dp A.f n (j+1))) :
    potential A.f x n ((j:ℝ)+1) ≤ potential A.f x ((n:ℝ)+1) ((j:ℝ)+1) +
      A.f 1 * max (q-x) 0 + ((j:ℝ)+1)*e := by
  let b := (j:ℝ)+1
  have hb : 0 ≤ b := by unfold b;positivity
  have pe : 0 ≤ e := by
    have u := lower A.cont n j hq
    linarith only [he,u]
  obtain ⟨z,hz,eq,_⟩ := realizes A.cont hx.2 n b
  have u : A.f z - A.f q ≤ price A.f n j*(z-q)+e := by
    have v := lower A.cont n j (show z ∈ unit from ⟨hx.1.trans hz.1,hz.2⟩)
    unfold mix at v he
    unfold price
    linarith only [v,he]
  have fee := h.fee n j
  rw [eq]
  rcases le_total z q with a|a
  · have d := pot_ge A.cont hz ((n:ℝ)+1) b
    unfold offer at d ⊢
    unfold b at d hb ⊢
    linarith only [d,mul_nonneg hb pe,mul_le_mul_of_nonneg_left
      (show z-x ≤ max (q-x) 0 from
        (sub_le_sub_right a x).trans (le_max_left _ _)) h.pos.le]
  rcases le_total x q with t|t
  · have d := pot_ge A.cont (show q ∈ Icc x 1 from ⟨t,hq.2⟩) ((n:ℝ)+1) b
    rw [max_eq_left (sub_nonneg.mpr t)]
    unfold offer at d ⊢
    unfold b at d hb ⊢
    linarith only [d,mul_le_mul_of_nonneg_left u hb,
      mul_le_mul_of_nonneg_right fee (sub_nonneg.mpr a)]
  · have v := chord_slope A t hz.1 pe u
    have d := pot_nn A.cont hx.2 ((n:ℝ)+1) b
    unfold offer
    unfold b at d hb ⊢
    linarith only [d,mul_le_mul_of_nonneg_left v hb,
      mul_le_mul_of_nonneg_right fee (sub_nonneg.mpr hz.1),
      mul_nonneg h.pos.le (le_max_right (q-x) 0)]

def perturb (f : ℝ → ℝ) (x K q : ℝ) :=
  K*f q-(f 1-f x)*q-f 1*max (q-x) 0

theorem cp (cf : Continuous f) (x K : ℝ) : Continuous (perturb f x K) := by
  unfold perturb
  fun_prop

theorem compare_dp (A : Maximizer k m) (h : Good A.f) (hx : x ∈ unit)
    (n j : ℕ) (hk : (j:ℝ) ≤ K) :
    dp (perturb A.f x K) n j ≤ K*dp A.f n j -
      (j:ℝ)*(A.f 1-A.f x)+potential A.f x n j := by
  induction n generalizing j with
  | zero =>
    have u := pot_ge A.cont (show (1:ℝ) ∈ Icc x 1 from ⟨hx.2,le_rfl⟩) 0 j
    rw [time_zero,time_zero,Nat.cast_zero]
    unfold offer at u
    linarith only [u]
  | succ n ih =>
    cases j with
    | zero =>
      rw [slot_zero,slot_zero,Nat.cast_zero,mul_zero,zero_mul,sub_zero,zero_add]
      exact pot_nn A.cont hx.2 _ _
    | succ j =>
      obtain ⟨p,hp,eq,_⟩ := attains (cp A.cont x K)
        (dp (perturb A.f x K) n j) (dp (perturb A.f x K) n (j+1))
      have v := mix_mono hp.1 hp.2 (ih j ((Nat.cast_le.mpr (Nat.le_succ j)).trans hk))
        (ih (j+1) hk)
      let e := dp A.f (n+1) (j+1) - A.f p - mix p (dp A.f n j) (dp A.f n (j+1))
      have he : 0 ≤ e := by unfold e; linarith only [lower A.cont n j hp]
      have u := one_step A h hx hp n j (show e=_ from rfl)
      have w := mul_le_mul_of_nonneg_left (pot_inc A hx.2 n j) hp.1
      rw [Nat.cast_succ] at hk v
      have b := mul_le_mul_of_nonneg_right hk he
      rw [dp,eq,reward,Nat.cast_succ,Nat.cast_succ]
      unfold e at b u
      unfold mix at b u v
      unfold mix
      unfold perturb at v ⊢
      linarith only [v,u,w,b]

def tail (x p : ℝ) := max (p-x) 0

theorem tail_cont (x : ℝ) : Continuous (tail x) := by unfold tail;fun_prop

theorem perturb_mass (k m : ℕ) (cf : Continuous f) (x K : ℝ) :
    supply k m (perturb f x K) =
      K*supply k m f-(f 1-f x)*((k:ℝ)+1)-f 1*supply k m (tail x) := by
  have a : Continuous (K • f) := continuous_const.mul cf
  have b : Continuous ((-(f 1-f x)) • (fun t : ℝ => t)) :=
    continuous_const.mul continuous_id'
  have c : Continuous ((-f 1) • tail x) := continuous_const.mul (tail_cont _)
  have e : perturb f x K =
      (K • f + (-(f 1-f x)) • (fun t : ℝ => t)) + (-f 1) • tail x := by
    funext t
    simp only [perturb,tail,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have ab : Continuous (K • f + (-(f 1-f x)) • (fun t : ℝ => t)) := a.add b
  rw [e,supply_add k m ab c,supply_add k m a b,supply_mul,supply_mul,supply_mul,
    linear]
  ring

theorem tail_bound {r : ℝ} (A : Maximizer k m) (hx : x ∈ Ioc (0:ℝ) 1)
    (hs : (k:ℝ)+1 ≤ ((k:ℝ)+m+2)*x) (hr : r = val (k+1) (k+m+2)) :
    ((k:ℝ)+1)*(1-r)*(A.f 1-A.f x) ≤ r*A.f 1*supply k m (tail x) := by
  have h := compare_dp A (good A) (Ioc_subset_Icc_self hx) (k+m+2) (k+1)
    (K:=(k:ℝ)+1) (by rw [Nat.cast_succ])
  have v := (test k m (cp A.cont _ _)).trans h
  have u := start_zero A hx (K := (k:ℝ)+1) (by positivity) hs
  have eq := A.root
  rw [matrix,show k+1+(m+1)=k+m+2 by omega] at eq
  rw [eq,perturb_mass k m A.cont,← hr] at v
  push_cast at v
  have b := congrArg (fun t : ℝ => ((k:ℝ)+1)*t) (identity A)
  rw [← hr] at b
  dsimp only at b
  linarith only [b,v,u]

end
end Prophet58.Score
