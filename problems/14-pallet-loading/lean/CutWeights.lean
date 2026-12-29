import FrameRegions

/-! A local form of the vacancy bound at the vertical edges.
The two periodic functions below are primitives of zero-mean stripe
weights. The product of their increments is additive on dissections.
It is at most a fixed multiple of the waste in every child, with a
strict inequality for a nonempty loss at an incompatible edge width.
This avoids transporting individual vacancies through a cut. -/

namespace PalletLoading.Cuts
open Lines

private def ridge (b r t : ℤ) := min ((b-r)*t) (r*(b-t))

private theorem slope {b r a c : ℤ} (hb : 0≤b) (ac : a≤c) :
    -(r*(c-a)) ≤ ridge b r c - ridge b r a ∧
    ridge b r c - ridge b r a ≤ (b-r)*(c-a) := by
  have p := mul_nonneg hb (sub_nonneg.mpr ac)
  unfold ridge
  constructor
  · rcases le_total ((b-r)*c) (r*(b-c)) with h|h
    · rw [min_eq_left h]
      linarith only [p,min_le_left ((b-r)*a) (r*(b-a))]
    · rw [min_eq_right h]
      linarith only [min_le_right ((b-r)*a) (r*(b-a))]
  · rcases le_total ((b-r)*a) (r*(b-a)) with h|h
    · rw [min_eq_left h]
      linarith only [min_le_left ((b-r)*c) (r*(b-c))]
    · rw [min_eq_right h]
      linarith only [p,min_le_right ((b-r)*c) (r*(b-c))]

private theorem wraps {b r a c : ℤ} (hr : 0≤r) (rb : r≤b) (ha : a≤b) (hc : 0≤c) :
    -(r*(b-a+c)) ≤ ridge b r c - ridge b r a ∧
    ridge b r c - ridge b r a ≤ (b-r)*(b-a+c) := by
  have hb := hr.trans rb
  have p := slope (r:=r) hb ha
  have q := slope (r:=r) hb hc
  have l : ridge b r 0=0 := by
    simp only [ridge,mul_zero,sub_zero,min_eq_left (mul_nonneg hr hb)]
  have h : ridge b r b=0 := by
    simp only [ridge,sub_self,mul_zero,min_eq_right (mul_nonneg (sub_nonneg.mpr rb) hb)]
  rw [h] at p
  rw [l] at q
  constructor
  · linarith only [p.1,q.1]
  · linarith only [p.2,q.2]

variable {b r W H U V D : ℕ}

private def level (b r x : ℕ) := ridge b r ↑(x%b : ℕ)
private def rise (b r x u : ℕ) := level b r (x+u) - level b r x

/-- At most one wrap is needed after reducing both summands. -/
theorem residues (hb : 0<b) (x u : ℕ) :
    x%b + u%b = (x+u)%b ∨ x%b + u%b = b+(x+u)%b := by
  have := Nat.mod_lt x hb
  have := Nat.mod_lt u hb
  rw [Nat.add_mod]
  by_cases h : x%b+u%b < b
  · exact .inl (Nat.mod_eq_of_lt h).symm
  · rw [Nat.mod_eq_sub_mod (not_lt.mp h),
      Nat.mod_eq_of_lt (show x%b+u%b-b<b by omega)]
    omega

private theorem slopes (hb : 0<b) (rb : r≤b) (x u : ℕ) :
    let X := rise b r x u
    let v : ℤ := ↑(u%b : ℕ)
    (-(r*v) ≤ X ∧ X ≤ (b-r:ℤ)*v ∧
      X ≤ r*(b-v:ℤ) ∧ -X ≤ (b-r:ℤ)*(b-v:ℤ)) := by
  have hr : 0≤(r:ℤ) := by omega
  have le : (r:ℤ)≤b := by omega
  have pos : 0≤(b:ℤ) := by omega
  have a := Nat.mod_lt x hb
  have t := Nat.mod_lt u hb
  have c := Nat.mod_lt (x+u) hb
  dsimp only [rise,level]
  rcases residues hb x u with h|h
  · have e : (↑(u%b):ℤ) = ↑((x+u)%b)-↑(x%b) := by omega
    have f : (b:ℤ)-↑(u%b)=b-↑((x+u)%b)+↑(x%b) := by omega
    have p := slope (r:=(r:ℤ)) pos (show (↑(x%b):ℤ)≤↑((x+u)%b) by omega)
    have q := wraps hr le (show (↑((x+u)%b):ℤ)≤b by omega)
      (show 0≤(↑(x%b):ℤ) by omega)
    rw [f,e]
    omega
  · have e : (↑(u%b):ℤ) = b-↑(x%b)+↑((x+u)%b) := by omega
    have f : (b:ℤ)-↑(u%b)=↑(x%b)-↑((x+u)%b) := by omega
    have p := wraps hr le (show (↑(x%b):ℤ)≤b by omega)
      (show 0≤(↑((x+u)%b):ℤ) by omega)
    have q := slope (r:=(r:ℤ)) pos (show (↑((x+u)%b):ℤ)≤↑(x%b) by omega)
    rw [f,e]
    omega

private theorem product {B R u v X Y d : ℤ} (hr : 0<R) (small : R+2≤B)
    (hu : 0≤u) (lu : u<B) (hv : 0≤v) (lv : v<B) (hd : 0≤d)
    (x : -u≤X ∧ X≤(B-1)*u ∧ X≤B-u ∧ -X≤(B-1)*(B-u))
    (y : -(R*v)≤Y ∧ Y≤(B-R)*v ∧ Y≤R*(B-v) ∧ -Y≤(B-R)*(B-v))
    (loss : u*v≤d ∨ (B-u)*(B-v)≤d) :
    X*Y ≤ (B-1)*(B-R)*d ∧
      (0≤X → (B-1)*(B-R)*d≤X*Y → d=0 ∨ u=1) := by
  let M := (B-1)*(B-R)
  have gap : R<M := (show R<B-1 by omega).trans_le
    (le_mul_of_one_le_right (by omega) (by omega))
  have mp : 0<M := hr.trans gap
  change X*Y ≤ M*d ∧ (0≤X → M*d≤X*Y → d=0 ∨ u=1)
  rcases lt_or_ge 0 (X*Y) with pos|nonpos
  · rcases mul_pos_iff.mp pos with ⟨xp,yp⟩|⟨xn,yn⟩
    · rcases loss with h|h
      · have up : 1≤u := by
          by_contra! bad
          have := x.2.1
          rw [show u=0 by omega,mul_zero] at this
          omega
        have vp : 0<v := by
          by_contra! bad
          have := y.2.1
          rw [show v=0 by omega,mul_zero] at this
          omega
        have bound : X*Y ≤ M*v := by
          rw [show M*v=(B-1)*((B-R)*v) by dsimp [M];ring]
          exact mul_le_mul (by omega) y.2.1 yp.le (by omega)
        have vd := (le_mul_of_one_le_left hv up).trans h
        refine ⟨bound.trans (mul_le_mul_of_nonneg_left vd mp.le),?_⟩
        intro _ tight
        right
        by_contra ne
        have less := (lt_mul_of_one_lt_left vp (show 1<u by omega)).trans_le h
        exact not_lt_of_ge (tight.trans bound) (mul_lt_mul_of_pos_left less mp)
      · have bound : X*Y ≤ R*((B-u)*(B-v)) := by
          rw [show R*((B-u)*(B-v))=(B-u)*(R*(B-v)) by ring]
          exact mul_le_mul x.2.2.1 y.2.2.1 yp.le (by omega)
        have dp := (mul_pos (sub_pos.mpr lu) (sub_pos.mpr lv)).trans_le h
        have lt := (bound.trans (mul_le_mul_of_nonneg_left h hr.le)).trans_lt
          (mul_lt_mul_of_pos_right gap dp)
        exact ⟨lt.le,fun _ t => absurd t (not_le.mpr lt)⟩
    · refine ⟨?_,fun z => absurd z (not_le.mpr xn)⟩
      rw [← neg_mul_neg X Y]
      rcases loss with h|h
      · have bound : (-X)*(-Y) ≤ R*(u*v) := by
          rw [show R*(u*v)=u*(R*v) by ring]
          exact mul_le_mul (by omega) (by omega) (by omega) hu
        exact bound.trans (mul_le_mul gap.le h (mul_nonneg hu hv) mp.le)
      · have bound : (-X)*(-Y) ≤ M*((B-u)*(B-v)) := by
          rw [show M*((B-u)*(B-v))=((B-1)*(B-u))*((B-R)*(B-v)) by
            dsimp [M]
            ring]
          exact mul_le_mul x.2.2.2 y.2.2.2 (by omega) (mul_nonneg (by omega) (by omega))
        exact bound.trans (mul_le_mul_of_nonneg_left h mp.le)
  · refine ⟨nonpos.trans (mul_nonneg mp.le hd),?_⟩
    intro _ tight
    left
    by_contra ne
    exact not_lt_of_ge (tight.trans nonpos) (mul_pos mp (by omega))

/-- The scale clears the two stripe denominators. -/
def scale (b r : ℕ) : ℤ := ((b:ℤ)-1)*((b:ℤ)-r)

def score (b r x y U V : ℕ) : ℤ := rise b 1 x U * rise b r y V

private theorem edge_rise (hb : 1<b) {x U : ℕ} (edge : x=0 ∨ (x+U)%b=1) :
    0≤rise b 1 x U := by
  unfold rise level ridge
  have a := Nat.mod_lt x (show 0<b by omega)
  have t := Nat.mod_lt (x+U) (show 0<b by omega)
  rcases edge with h|h
  · rw [h] at t
    rw [h,Nat.zero_mod]
    simp only [Nat.cast_one,Nat.cast_zero,mul_zero,sub_zero,one_mul]
    exact sub_nonneg.mpr ((min_le_left _ _).trans
      (le_min (mul_nonneg (by omega) (by omega)) (by omega)))
  · rw [h]
    simp only [Nat.cast_one,mul_one,one_mul,min_self]
    apply sub_nonneg.mpr
    by_cases z : x%b=0
    · rw [z,Nat.cast_zero,mul_zero]
      exact (min_le_left _ _).trans (by omega)
    · exact (min_le_right _ _).trans (by omega)

/-- Every piece pays at least its score, after scaling. At equality, a
piece touching a vertical board edge is perfect or one modulo b in width. -/
theorem local_bound (hr : 0<r) (small : r+2≤b)
    (barrier : bar U V b≤D) (x y : ℕ) :
    score b r x y U V ≤ scale b r * D ∧
    ((x=0 ∨ (x+U)%b=1) → scale b r * D ≤ score b r x y U V → D=0 ∨ U%b=1) := by
  have hb : 0<b := by omega
  have u := Nat.mod_lt U hb
  have v := Nat.mod_lt V hb
  have h := slopes hb (show 1≤b by omega) x U
  simp only [Nat.cast_one,one_mul] at h
  have k := slopes hb (show r≤b by omega) y V
  have lower : (↑(U%b):ℤ)*↑(V%b)≤D ∨
      ((b:ℤ)-↑(U%b))*((b:ℤ)-↑(V%b))≤D := by
    rw [bar,min_le_iff] at barrier
    rcases barrier with c|c
    · exact Or.inl (by exact_mod_cast c)
    · right
      rw [← Nat.cast_sub u.le,← Nat.cast_sub v.le]
      exact_mod_cast c
  have res := product (show 0<(r:ℤ) by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h k lower
  exact ⟨res.1,fun e big => by
    have := res.2 (edge_rise (by omega) e) big
    omega⟩

private theorem zero_level (b r : ℕ) : level b r 0=0 := by
  have pos : 0≤(r:ℤ)*b := mul_nonneg (by omega) (by omega)
  simp only [level,ridge,Nat.zero_mod,Nat.cast_zero,mul_zero,sub_zero,min_eq_left pos]

theorem board_score (w : W%b=1) (h : H%b=r) :
    score b r 0 0 W H=scale b r * r := by
  simp only [score,rise,zero_add,zero_level,sub_zero]
  simp only [level,ridge,w,h,Nat.cast_one,
    mul_one,one_mul,min_self]
  rw [mul_comm ((b:ℤ)-r),min_self]
  unfold scale
  ring

theorem score_next (b r x y U V H : ℕ) :
    score b r x y (U+V) H=score b r x y U H + score b r (x+U) y V H := by
  simp only [score,rise,add_assoc]
  ring

theorem score_above (b r x y W U V : ℕ) :
    score b r x y W (U+V)=score b r x y W U + score b r x (y+U) W V := by
  simp only [score,rise,add_assoc]
  ring

theorem score_wheel (b r x m e t l h : ℕ) :
    score b r 0 0 (x+m+e) (t+l+h) =
      score b r 0 0 x (t+l) + score b r 0 (t+l) (x+m) h +
      score b r x 0 (m+e) t + score b r (x+m) t e (l+h) + score b r x t m l := by
  simp only [score,rise,zero_add,add_assoc]
  ring

#print axioms local_bound
#print axioms score_wheel
end PalletLoading.Cuts
