import Prophet58.MatchTheory

/-! The comparison law has larger failure probabilities at both
thresholds. Two scalar applications of the intermediate value
theorem then give a law matching both counts simultaneously. -/
namespace Prophet58.Match
noncomputable section
open Real Set Filter Topology

structure Point (k r d u : ℕ) where
  z : ℝ
  w : ℝ
  t : ℝ
  gt : k < z
  pos : 0 < w
  low : 0 < t
  high : t < 1
  cap : w*t^(r+1) < 1
  price : k*(1+z*t^(d+u+1)) < z
  cut : trial k r d u z w t < poly k r (t^(d+u+1))
  small : 0 < poly k r ((t^(d+u+1))^2)
  left : poly k r (t^(d+u+1)) < w^(d+u+1)*poly k (d+u) (w*t^(r+1))
  right : poly k r ((t^(d+u+1))^2) < w^(d+u+1)*poly k (d+u) (w*(t^(r+1))^2)
  split : (t^(d+u+1))^(r+1)*(w^(d+u+1)*poly k (d+u) (w*(t^(r+1))^2)) <
    poly k r (t^(d+u+1))

variable {k r d u : ℕ}

theorem existence (hk : 0 < k) (hr : 0 < r) (hu : 0 < u)
    (lo : (r+1)*u < d+u+1) (hi : d+u+1 ≤ (r+1)*(u+1))
    (cond : d+u+1=(r+1)*(u+1) → 2 ≤ k) : Nonempty (Point k r d u) := by
  obtain ⟨z,w,hz,hw,hg,hq⟩ := choose_constants hk hr hu lo hi cond
  have hp := coef_pos k r hk
  have a : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := by
    apply near (f := fun t => t) (g := fun _ => 1) continuous_id' continuous_const
    exact zero_lt_one
  have b : ∀ᶠ t : ℝ in 𝓝[>] 0, w*t^(r+1) < 1 := by
    apply near (f := fun t => w*t^(r+1)) (g := fun _ => 1) (by fun_prop) continuous_const
    simp
  have c : ∀ᶠ t : ℝ in 𝓝[>] 0, k*(1+z*t^(d+u+1)) < z := by
    apply near (f := fun t => k*(1+z*t^(d+u+1))) (g := fun _ => z)
      (by fun_prop) continuous_const
    simpa using hz
  let s (t : ℝ) := t^(d+u+1)
  let p (t : ℝ) := t^(r+1)
  have sc : Continuous s := continuous_id'.pow _
  have pc : Continuous p := continuous_id'.pow _
  have l : ∀ᶠ t : ℝ in 𝓝[>] 0, trial k r d u z w t < poly k r (s t) := by
    apply near (f := trial k r d u z w) (g := fun t => poly k r (s t))
      (trial_cont _ _ _ _ _ _) ((poly_cont k r).comp sc)
    simpa [s,leading] using hq
  have j : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < poly k r ((s t)^2) := by
    apply near (f := fun _ => 0) (g := fun t => poly k r ((s t)^2))
      continuous_const ((poly_cont k r).comp (sc.pow 2))
    simpa [s,leading] using hp
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, poly k r (s t) <
        w^(d+u+1)*poly k (d+u) (w*p t) := by
    apply near (f := fun t => poly k r (s t)) (g := fun t => w^(d+u+1)*poly k (d+u) (w*p t))
      ((poly_cont k r).comp sc)
      (continuous_const.mul ((poly_cont _ _).comp (continuous_const.mul pc)))
    simpa [s,p,leading,mul_comm] using hg
  have h' : ∀ᶠ t : ℝ in 𝓝[>] 0, poly k r ((s t)^2) <
        w^(d+u+1)*poly k (d+u) (w*(p t)^2) := by
    apply near (f := fun t => poly k r ((s t)^2))
      (g := fun t => w^(d+u+1)*poly k (d+u) (w*(p t)^2))
      ((poly_cont k r).comp (sc.pow 2))
      (continuous_const.mul ((poly_cont _ _).comp (continuous_const.mul (pc.pow 2))))
    simpa [s,p,leading,mul_comm] using hg
  have f : ∀ᶠ t : ℝ in 𝓝[>] 0, (s t)^(r+1)*
      (w^(d+u+1)*poly k (d+u) (w*(p t)^2)) < poly k r (s t) := by
    apply near (f := fun t => (s t)^(r+1)*(w^(d+u+1)*poly k (d+u) (w*(p t)^2)))
      (g := fun t => poly k r (s t))
      ((sc.pow _).mul (continuous_const.mul ((poly_cont _ _).comp (continuous_const.mul (pc.pow 2)))))
      ((poly_cont k r).comp sc)
    simpa [s,p,leading] using hp
  obtain ⟨t,v,A,B,C,D,E,F,G,H⟩ :=
    ((near_pos 0).and (a.and (b.and (c.and (l.and (j.and (h.and (h'.and f)))))))).exists
  exact ⟨⟨z,w,t,hz,hw,v,A,B,C,D,E,F,G,H⟩⟩

namespace Point
variable (P : Point k r d u)

def S := P.t^(d+u+1)
def p := P.t^(r+1)
def X := P.w*P.p
def Y := P.w*P.p^2

theorem zpos : 0 < P.z := (Nat.cast_nonneg _).trans_lt P.gt
theorem spos : 0 < P.S := pow_pos P.low _
theorem ppos : 0 < P.p := pow_pos P.low _
theorem slt : P.S < 1 := pow_lt_one₀ P.low.le P.high (by omega)
theorem plt : P.p < 1 := pow_lt_one₀ P.low.le P.high (by omega)
theorem ypos : 0 < P.Y := mul_pos P.pos (pow_pos P.ppos _)
theorem yx : P.Y < P.X := mul_lt_mul_of_pos_left
  (by rw [sq];exact mul_lt_of_lt_one_right P.ppos P.plt) P.pos

theorem relation : P.p^(d+u+1)=P.S^(r+1) := by
  rw [p,S,← pow_mul,← pow_mul,Nat.mul_comm]

theorem left_cross : miss k r P.S < miss k (d+u) P.X := by
  have e := mul_lt_mul_of_pos_left P.left (pow_pos P.spos (r+1))
  rw [factor,factor,X,mul_pow,P.relation]
  unfold p S at *
  linarith only [e]

theorem right_cross : miss k r (P.S^2) < miss k (d+u) P.Y := by
  have e := mul_lt_mul_of_pos_left P.right (pow_pos (pow_pos P.spos 2) (r+1))
  have b : (P.p^2)^(d+u+1)=(P.S^2)^(r+1) := by
    rw [← pow_mul,Nat.mul_comm 2 (d+u+1),pow_mul,P.relation,
      ← pow_mul,← pow_mul,Nat.mul_comm _ 2]
  rw [factor,factor,Y,mul_pow,b]
  unfold p S at *
  linarith only [e]

theorem middle : miss k (d+u) P.Y < miss k r P.S := by
  have e := mul_lt_mul_of_pos_left P.split (pow_pos P.spos (r+1))
  have b : (P.p^2)^(d+u+1)=(P.S^(r+1))^2 := by
    rw [← pow_mul,Nat.mul_comm 2 _,pow_mul,P.relation]
  rw [factor,factor,Y,mul_pow,b]
  unfold p S at *
  linarith only [e]

theorem root {x y v : ℝ} {j b : ℕ} (h : x < y)
    (a : miss j b x < v) (e : v < miss j b y) :
    ∃ z, x < z ∧ z < y ∧ miss j b z = v := by
  obtain ⟨z,hz,q⟩ := intermediate_value_Icc h.le (miss_cont j b).continuousOn
    (show v ∈ Icc (miss j b x) (miss j b y) from ⟨a.le,e.le⟩)
  exact ⟨z,hz.1.lt_of_ne (fun g => a.ne ((congrArg (miss j b) g).trans q)),
    hz.2.lt_of_ne (fun g => e.ne (q.symm.trans (congrArg (miss j b) g))),q⟩

theorem solution :
    ∃ x y, 0 < y ∧ y < x ∧ x < P.X ∧ y < P.Y ∧
      miss k (d+u) x = miss k r P.S ∧ miss k (d+u) y = miss k r (P.S^2) := by
  have a : miss k (d+u) 0 < miss k r (P.S^2) := by
    rw [factor,factor,zero_pow (by omega : d+u+1 ≠ 0),zero_mul]
    exact mul_pos (pow_pos (pow_pos P.spos _) _) P.small
  obtain ⟨x,hx,hx',eq⟩ := root P.yx P.middle P.left_cross
  obtain ⟨y,hy,hy',e⟩ := root P.ypos a P.right_cross
  exact ⟨x,y,hy,hy'.trans hx,hx',hy',eq,e⟩

end Point
end
end Prophet58.Match
