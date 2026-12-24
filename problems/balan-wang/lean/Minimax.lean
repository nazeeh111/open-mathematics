import Majority

/-! Matching lower bounds for every decoder, with no measurability or
continuity hypothesis. The signal floor, noise radius, error bound
and frame bound are all squared. -/

namespace CriticalFrames.Geometry.Recovery
noncomputable section
open Finset

variable {m n : ℕ} {a e r b : ℝ} {A : ArrayR n m}

/-- A decoder with maximum squared error at most b on the specified data. -/
def attainable (A : ArrayR n m) (r e b : ℝ) : Prop :=
  ∃ D : Vec n → Vec m, ∀ x y, r ≤ sq x → sq (amplitude A x-y) ≤ e → delta x (D y) ≤ b

lemma two_bounds (x z w : Vec m) (hx : delta x w ≤ b) (hz : delta z w ≤ b) :
    delta x z ≤ 4*b := by
  rw [delta_comm,face_left] at hx hz
  rw [←face_delta w x z,delta]
  refine le_trans (min_le_left _ _) ?_
  have hp := sq_ge ((w-face w x)+(w-face w z))
  simp only [sq,ip_add,add_ip,ip_sub,sub_ip] at hx hz hp ⊢
  linarith only [hx,hz,hp]

lemma large_null {S : Sites n} (h : S.card < m) (t : ℝ) :
    ∃ v, t ≤ sq v ∧ Null A S v := by
  obtain ⟨v,hv,hz,_⟩ := nullspace (fun k => row (A k)) S ∅ (by simpa using h)
  let c := Real.sqrt (max t 0 / sq v)
  have hp := sq_pos hv
  refine ⟨c • v,?_,?_⟩
  · rw [sq_smul,show c ^ 2 = max t 0 / sq v from
          Real.sq_sqrt (div_nonneg (le_max_right _ _) hp.le),
          div_mul_cancel₀ _ hp.ne']
    exact le_max_left _ _
  · intro i hi
    have he : ip (A i) v = 0 := hz i hi
    rw [ip_smul,he,mul_zero]

lemma pair_separation (u v : Vec m) (hu : sq u ≤ sq v) :
    delta (v+u) (v-u) = 4*sq u := by
  have first : v+u-(v-u) = (2:ℝ) • u := by
    rw [two_smul,sub_eq_add_neg,neg_sub]
    simp only [sub_eq_add_neg,add_assoc,add_left_comm,add_comm,add_neg_cancel_left,add_neg_cancel,add_zero]
  have second : v+u+(v-u) = (2:ℝ) • v := by
    rw [two_smul,sub_eq_add_neg,add_add_add_comm v u v (-u),add_neg_cancel,add_zero]
  rw [delta, first, second, sq_smul, sq_smul, min_eq_left (by linarith)]
  ring

lemma pair_data {S : Sites n} {v : Vec m} (hv : Null A Sᶜ v) (u : Vec m) :
    sq (amplitude A (v+u) - amplitude A (v-u)) ≤ 4*(∑ i ∈ S, ip (A i) u ^ 2) := by
  let f (i : Fin n) := (|ip (A i) (v+u)|-|ip (A i) (v-u)|)^2
  have zero : ∑ i ∈ Sᶜ, f i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [f,hv i hi]
  rw [sq_sum]
  change ∑ i, f i ≤ _
  rw [←sum_add_sum_compl S f,zero,add_zero,mul_sum]
  apply sum_le_sum
  intro i _
  unfold f
  rw [scalar_identity,ip_add,ip_sub]
  refine le_trans (min_le_left _ _) ?_
  exact le_of_eq (by ring)

lemma midpoint (x z : Vec n) (h : sq (x-z) ≤ 4*e) :
    ∃ y, sq (x-y) ≤ e ∧ sq (z-y) ≤ e := by
  refine ⟨(1/2:ℝ) • (x+z),?_,?_⟩ <;>
    simp only [sq,ip_add,add_ip,sub_ip,ip_sub,ip_smul,smul_ip] at h ⊢ <;>
    linarith only [h]

lemma forced_error (count : n+1=2*m) (h : attainable A r e b)
    {S : Sites n} (hs : S.card=m) (u : Vec m) (hu : ∑ i ∈ S, ip (A i) u^2 ≤ e) :
    sq u ≤ b := by
  have hc : Sᶜ.card < m := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨v,hv,hz⟩ := large_null (A:=A) hc (max (sq u) (2*(r+sq u)))
  have h1 : sq u ≤ sq v := le_trans (le_max_left _ _) hv
  have h2 : 2*(r+sq u) ≤ sq v := le_trans (le_max_right _ _) hv
  have big1 : r ≤ sq (v+u) := by
    have hp := sq_ge (v+(2:ℝ) • u)
    simp only [sq,ip_add,add_ip,smul_ip,ip_smul] at hp h2 ⊢
    linarith only [hp,h2]
  have big2 : r ≤ sq (v-u) := by
    have hp := sq_ge (v-(2:ℝ) • u)
    simp only [sq,ip_sub,sub_ip,smul_ip,ip_smul] at hp h2 ⊢
    linarith only [hp,h2]
  obtain ⟨D,hd⟩ := h
  obtain ⟨y,hx,ht⟩ := midpoint _ _ ((pair_data hz u).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num)))
  have he := two_bounds _ _ _ (hd _ y big1 hx) (hd _ y big2 ht)
  rw [pair_separation _ _ h1] at he
  linarith

/-- A uniform squared error guarantee forces a lower bound for every block,
regardless of the noise level or the prescribed signal floor. -/
theorem necessary (count : n+1=2*m) (he : 0 < e) (hb : 0 < b)
    (h : attainable A r e b) : Bound A (e/b) := by
  intro S hs u
  let q := ∑ i ∈ S, ip (A i) u^2
  have hq : 0 ≤ q := sum_nonneg (fun _ _ => sq_nonneg _)
  by_contra! hn
  change q < e/b * sq u at hn
  have hpos : 0 < sq u := pos_of_mul_pos_right (hq.trans_lt hn) (div_pos he hb).le
  have strict : b*q < e*sq u := by
    rw [div_mul_eq_mul_div] at hn
    exact (lt_div_iff₀' hb).mp hn
  have grow (t : ℝ) (ht : 0 ≤ t) (hle : t*q ≤ e) : t*sq u ≤ b := by
    have h1 : ∑ i ∈ S, ip (A i) (Real.sqrt t • u)^2 ≤ e := by
      simp only [ip_smul,mul_pow,Real.sq_sqrt ht,←mul_sum]
      exact hle
    have h2 := forced_error count h hs _ h1
    rwa [sq_smul,Real.sq_sqrt ht] at h2
  rcases hq.eq_or_lt with hzero|hp
  · have hd := grow ((b+1)/sq u) (div_nonneg (by linarith) hpos.le)
      (by rw [←hzero,mul_zero]; exact he.le)
    rw [div_mul_cancel₀ _ hpos.ne'] at hd
    linarith only [hd]
  · have hd := grow (e/q) (div_pos he hp).le (le_of_eq (div_mul_cancel₀ _ hp.ne'))
    rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hd
    exact not_lt.mpr hd strict

/-- At small relative noise the converse holds for every proposed positive
squared error b. This describes the whole set of achievable bounds. -/
theorem minimax (count : n+1=2*m) (ha : 0 < a) (h : Bound A a)
    (he : 0 < e) (hb : 0 < b)
    (small_range : 3*e < a*r ∨ (m%2=1 ∧ 5*e < 2*a*r)) :
    attainable A r e b ↔ Bound A (e/b) := by
  refine ⟨necessary count he hb,?_⟩
  intro htarget
  let t := max a (e/b)
  have ht : 0 < t := ha.trans_le (le_max_left _ _)
  have cert : Bound A t := by
    rcases le_total a (e/b) with hl|hl
    · rwa [show t = e/b from max_eq_right hl]
    · rwa [show t = a from max_eq_left hl]
  have done {x : Vec m} {y : Vec n} (D : Vec n → Vec m) (ey : sq (amplitude A x-y) ≤ e)
      (guarantee : t * delta x (D y) ≤ sq (amplitude A x-y)) : delta x (D y) ≤ b := by
    apply le_of_mul_le_mul_left _ ht
    exact guarantee.trans (ey.trans ((div_le_iff₀ hb).mp (le_max_right a (e/b))))
  have cert' : ∀ S : Sites n, S.card=m → ∀ x : Vec m,
      t * (∑ j, x j ^ 2) ≤ ∑ i ∈ S, (∑ j, A i j * x j)^2 := by
    simpa only [Bound,ip,sq_sum] using cert
  have large (x : Vec m) (hx : r ≤ sq x) : a*r ≤ t*sq x :=
    le_trans (mul_le_mul_of_nonneg_left hx ha.le)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_ge _))
  rcases small_range with sm|⟨odd,sm⟩
  · obtain ⟨D,_,hd⟩ := sharp_amplitude A count ht cert'
    refine ⟨D, fun x y hx hy => done D hy (hd y x ?_)⟩
    linarith only [sm,hy,large x hx]
  · obtain ⟨D,_,hd⟩ := sharp_odd A count odd ht cert'
    refine ⟨D, fun x y hx hy => done D hy (hd y x ?_)⟩
    linarith only [sm,hy,large x hx]

end
end CriticalFrames.Geometry.Recovery
#print axioms CriticalFrames.Geometry.Recovery.necessary
#print axioms CriticalFrames.Geometry.Recovery.minimax
