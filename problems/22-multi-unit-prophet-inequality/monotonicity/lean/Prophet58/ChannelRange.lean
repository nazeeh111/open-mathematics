import Prophet58.ChannelClock
import Prophet58.ChannelPrices
import Prophet58.ChannelFraction
import Prophet58.ChannelOrdinates

/-! The range of the normalized step and its two extremal values.
All conditions on the endpoints of a time slab are integral. -/
namespace Prophet58.Channel
noncomputable section
open Real Set
set_option maxHeartbeats 1200000

def mesh (n : ℕ) : ℝ := 1/√(n:ℝ)

structure Good (m : Meta) : Prop where
  lo : 5 ≤ m.zone.low
  order : m.zone.low ≤ m.zone.high
  upper : m.zone.high ≤ 4449
  cap : m.zone.high ≤ m.cap^2
  res : 1 ≤ m.zone.R
  rad : 1 ≤ m.zone.J
  span : 2*m.zone.J+1 ≤ 4*m.zone.R
  deg : m.j+1 ≤ size
  slope : slopeTest m.j m.mu m.rates = true

theorem good {m : Meta} (h : m.ok = true) : Good m := by
  simp only [Meta.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,b,c,d,e,f,g,i,_⟩,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,i,j⟩

variable {m : Meta} {l u k : ℕ} {a : Stage} {x y t : ℝ}

theorem Good.den (h : Good m) : 0 < (m.zone.denom:ℝ) :=
  Band.den_pos ((by decide : 0 < 5).trans_le h.lo) h.order

theorem Good.scale (h : Good m) : 0 < m.zone.scaleX :=
  Band.scale_pos h.res

theorem mesh_pos (h : 0 < k) : 0 < mesh k := by unfold mesh; positivity

theorem mesh_sq (h : 0 < k) : (k:ℝ)*(mesh k)^2=1 := by
  rw [mesh, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow,
     mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.ne')]

theorem mesh_le (hl : 0 < l) (ho : l ≤ u) : mesh u ≤ mesh l :=
  div_le_div_of_nonneg_left zero_le_one (by positivity)
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr ho))

theorem mesh_small (h : 5 ≤ k) : mesh k ≤ 1/2 := by
  have p : 2 ≤ √(k:ℝ) := by
    apply (le_sqrt (by norm_num) (Nat.cast_nonneg k)).mpr
    linarith only [show (5:ℝ) ≤ k by exact_mod_cast h]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) p

theorem ratio_eq (h : Good m) :
    m.zone.ratio = inflation (mesh m.zone.high) (mesh m.zone.low) := by
  have p := (show 0 < 5 by decide).trans_le h.lo
  have q := p.trans_le h.order
  rw [inverse_square (mesh_pos q) (mesh_pos p) (mesh_sq q) (mesh_sq p)]
  rw [Band.ratio,Band.numer,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h.order,
    add_div,div_self h.den.ne']
  simp only [Band.denom,Nat.cast_mul,Nat.cast_ofNat]

theorem shift_limit {r s v : ℕ} (hk : 0 < k) (a : (r*s)^2 ≤ k*v^2) :
    mesh k * ((r:ℝ)*((s:ℝ)/S)) ≤ shift v := by
  have e : ((r:ℝ)*s)^2 ≤ k*(v:ℝ)^2 := by exact_mod_cast a
  have h : (r:ℝ)*s ≤ √(k:ℝ)*v := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (√(k:ℝ)), sq_sqrt (Nat.cast_nonneg _)]
    exact e
  have hp : 0 < √(k:ℝ) := by positivity
  rw [mesh,shift,← mul_div_assoc (r:ℝ),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ S_pos.le
  rw [one_div,inv_mul_le_iff₀ hp]
  exact h

def cut (m : Meta) (a : Stage) := (m.zone.R:ℝ)*gate a

theorem allowed_limits (h : Good m) (z : a.allowed m.task = true) :
    a.lo/S+2 ≤ m.zone.offset ∧ a.hi/S+2 ≤ m.zone.offset ∧
    mesh m.zone.low * cut m a ≤ shift a.lo ∧ mesh m.zone.high * cut m a ≤ shift a.hi := by
  rw [Stage.allowed,decide_eq_true_eq] at z
  obtain ⟨_,_,_,_,_,i,j,p,q⟩ := z
  have l := (show 0 < 5 by decide).trans_le h.lo
  exact ⟨i,j,shift_limit l p,shift_limit (l.trans_le h.order) q⟩

theorem between_shifts {v w : ℕ} {r : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (a : r*x ≤ shift v) (b : r*y ≤ shift w) :
    r*((1-t)*x+t*y) ≤ (1-t)*shift v+t*shift w := by
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left b ht.1]

theorem cover_index {n : ℕ} (hs : 0 < x) (hu : x < (n:ℝ)-1) :
    ∃ i : ℕ, i+1 < n ∧ ∃ u ∈ Icc (0:ℝ) 1, x=i+u := by
  let i := ⌊x⌋₊
  have p : (i:ℝ) ≤ x := Nat.floor_le hs.le
  have q : x < (i:ℝ)+1 := Nat.lt_floor_add_one x
  have e : (i:ℝ)+1 < n := by linarith only [p,hu]
  exact ⟨i,by exact_mod_cast e,x-i,
    ⟨sub_nonneg.mpr p,by linarith only [q]⟩,by ring⟩

end
end Prophet58.Channel
