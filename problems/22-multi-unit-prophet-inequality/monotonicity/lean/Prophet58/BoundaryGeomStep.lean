import Prophet58.BoundaryGeomPut

/-! A single adaptive choice followed by the constant upper action
cannot increase any put expectation for a rejection period. -/
namespace Prophet58.Geom
noncomputable section
open Real
set_option maxHeartbeats 750000

variable {q u : ℝ}

private theorem twice {s : ℝ} (hs : 0 ≤ s) (hb : s ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) : 2-(n:ℝ)*(1-s^2) ≤ 2*s^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; linarith
  | succ n hn ih =>
    have t : s^n ≤ s := by
      have a := pow_le_pow_of_le_one hs hb (by omega : 1 ≤ n)
      rwa [pow_one] at a
    have r := mul_le_mul_of_nonneg_right
      (show 2*s^n ≤ 1+s by linarith only [hb,t]) (sub_nonneg.mpr hb)
    rw [Nat.cast_succ,pow_succ s n]
    linarith only [ih,r]

private theorem tangent (hq : 0 ≤ q) (hu : q < 1) (hp : 0 ≤ u)
    {l : ℕ} (hl : 1 ≤ l) :
    u*(q-l*(1-q)+(1-u)) ≤ q^(l+1) := by
  have h := twice (sqrt_nonneg q) (Real.sqrt_le_one.mpr hu.le)
    (show 2 ≤ l+1 by omega)
  rw [Nat.cast_succ,sq_sqrt hq] at h
  have s := sq_nonneg ((√q)^(l+1)-u)
  have r : ((√q)^(l+1))^2=q^(l+1) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,sq_sqrt hq]
  linarith only [mul_le_mul_of_nonneg_left h hp,s,r]

private theorem bracket (hu : q < 1) (ha : 0 < u) (hb : u ≤ q) :
    ∃ l : ℕ, 1 ≤ l ∧ q^(l+1) ≤ u ∧ u ≤ q^l := by
  have ex := exists_pow_lt_of_lt_one ha hu
  obtain ⟨l,hl⟩ : ∃ l, Nat.find ex = l+1 := by
    have pos : Nat.find ex ≠ 0 := by
      intro e
      have v := Nat.find_spec ex
      rw [e,pow_zero] at v
      exact not_lt.mpr (hb.trans hu.le) v
    exact ⟨Nat.find ex-1,by omega⟩
  have h : q^(l+1) < u := by rw [← hl]; exact Nat.find_spec ex
  refine ⟨l,?_,h.le,le_of_not_gt (Nat.find_min ex (show l < Nat.find ex by omega))⟩
  by_contra! hx
  rw [show l=0 by omega,zero_add,pow_one] at h
  exact not_lt.mpr hb h

private theorem extend (hq : 0 ≤ q) (hu : q < 1) (ha : 0 < u) (hb : u ≤ q)
    (z : ℝ) (n : ℕ) : u*chord q (z+(1-u)) n ≤ put q z := by
  obtain ⟨l,hl,lo,hi⟩ := bracket hu ha hb
  let y := z+n*(1-q)
  let a := q-l*(1-q)
  have top : u*(a+(1-u)) ≤ q^(l+1) := tangent hq hu ha.le hl
  have xa : q^l*(a+l*(1-q))=q^(l+1) := by
    unfold a
    rw [pow_succ]
    ring
  have xb : q^(l+1)*(a+((l:ℝ)+1)*(1-q))=q^(l+1) := by
    unfold a; ring
  have e : u*chord q (z+(1-u)) n = q^n*(u*(y+(1-u))) := by
    unfold chord y; ring
  rw [e]
  rcases le_total a y with ord|ord
  · have up : u*(y+(1-u)) ≤ q^l*(y+l*(1-q)) := by
      linarith only [top,xa,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr ord)]
    refine (mul_le_mul_of_nonneg_left up (pow_nonneg hq n)).trans ?_
    convert below hq hu z (n+l) using 1
    unfold chord y; rw [Nat.cast_add,pow_add]; ring
  · have up : u*(y+(1-u)) ≤ q^(l+1)*(y+((l:ℝ)+1)*(1-q)) := by
      linarith only [top,xb,mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr ord)]
    refine (mul_le_mul_of_nonneg_left up (pow_nonneg hq n)).trans ?_
    convert below hq hu z (n+(l+1)) using 1
    unfold chord y; rw [Nat.cast_add,Nat.cast_succ,pow_add]; ring

theorem one_step (hq : 0 ≤ q) (hu : q < 1) (ha : 0 ≤ u) (hb : u ≤ q) (z : ℝ) :
    (1-u)*max 0 (z-u)+u*put q (z+(1-u)) ≤ put q z := by
  rcases le_total u z with e|e
  · rw [max_eq_right (sub_nonneg.mpr e),put_right hq hu (by linarith only [e,hu] :
      q ≤ z+(1-u))]
    linarith only [at_zero hq hu z]
  rw [max_eq_left (sub_nonpos.mpr e),mul_zero,zero_add]
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact put_nonneg hq hu z
  exact mul_put h (extend hq hu h hb z)

end
end Prophet58.Geom
