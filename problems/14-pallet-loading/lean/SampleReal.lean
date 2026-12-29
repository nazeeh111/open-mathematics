import SampleTable
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring

/-! Rational sampling suffices for arbitrary real ratios.

Taking running maxima of the rational tables preserves every crossing
bound. This gives monotone interpolation. A real test can now be
approached from below by rounding its scale and wall down, with no
assumption on the continuity of the function giving the least wall.
-/

namespace PalletLoading.Support.Sampling
open Finset AxisChange

variable {P W H u v k l m L r p q n : ℕ} {C D : ℕ → ℕ}

/-- A change to ratio z fits below the real wall p+t if every old
fitting sum is sent below it. The minimal wall is one such choice. -/
def RealDemand (W u v k : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (z : ℝ) (p : ℕ) (t : ℝ), 0≤z → 0≤t → t<1 →
    (∀ i j : ℕ, i*u+j*v≤W → (i:ℝ)+j*z ≤ (p:ℝ)+t) →
    k*z ≤ (1-t)*C p+t*C (p+1)

/-- The table constraints with arbitrary nonnegative real ratios and
any supporting walls on both axes. -/
def RealTable (W H u v k l : ℕ) : Prop :=
  ∃ C D : ℕ → ℕ,
    (∀ p q : ℕ, W/u≤p → H/u≤q → C p+D q≤p*q) ∧
    RealDemand W u v k C ∧ RealDemand H u v l D

private def hull (P : ℕ) (C : ℕ → ℕ) (p : ℕ) := (Icc P p).sup C

private theorem lower (C : ℕ → ℕ) (lo : P≤q) (hi : q≤p) :
    C q ≤ hull P C p := le_sup (mem_Icc.mpr ⟨lo,hi⟩)

private theorem rise (P : ℕ) (C : ℕ → ℕ) : hull P C p ≤ hull P C (p+1) := by
  refine Finset.sup_le fun q h => ?_
  obtain ⟨a,b⟩ := mem_Icc.mp h
  exact lower C a (b.trans (Nat.le_succ _))

private theorem preserve (b : ∀ p q : ℕ, W/u≤p → H/u≤q → C p+D q≤p*q)
    (hp : W/u≤p) (hq : H/u≤q) :
    hull (W/u) C p + hull (H/u) D q ≤ p*q := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup (Icc (W/u) p) ⟨p,mem_Icc.mpr ⟨hp,le_rfl⟩⟩ C
  obtain ⟨j,hj,f⟩ := exists_mem_eq_sup (Icc (H/u) q) ⟨q,mem_Icc.mpr ⟨hq,le_rfl⟩⟩ D
  obtain ⟨a,c⟩ := mem_Icc.mp hi
  obtain ⟨d,g⟩ := mem_Icc.mp hj
  unfold hull
  rw [e,f]
  exact (b i j a d).trans (Nat.mul_le_mul c g)

private theorem tilt {a b i j : ℕ} (h : a≤b) (e : i≤j) (f : j≤m) :
    (m-i)*a+i*b ≤ (m-j)*a+j*b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have x : (m-i)*a+i*a=m*a := by rw [← add_mul,Nat.sub_add_cancel (e.trans f)]
  have y : (m-j)*a+j*a=m*a := by rw [← add_mul,Nat.sub_add_cancel f]
  rw [mul_add,mul_add]
  have := Nat.mul_le_mul_right d e
  omega

private theorem larger (C : ℕ → ℕ) (hm : 0<m) (lo : P≤L/m)
    (hi : L≤p*m+r) (hr : r<m) :
    interpolate C m L ≤ (m-r)*hull P C p+r*hull P C (p+1) := by
  have rem := Nat.mod_lt L hm
  have up : L/m<p+1 := by
    rw [Nat.div_lt_iff_lt_mul hm,add_mul,one_mul]
    omega
  have a := lower C lo (show L/m≤p by omega)
  unfold interpolate
  rcases lt_or_eq_of_le (show L/m≤p by omega) with h|h
  · have b := lower C (show P≤L/m+1 by omega) (show L/m+1≤p by omega)
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ b)).trans
    rw [← add_mul,Nat.sub_add_cancel rem.le]
    exact le_trans (le_of_eq (by rw [← add_mul,Nat.sub_add_cancel hr.le] :
        m*hull P C p = (m-r)*hull P C p+r*hull P C p))
      (Nat.add_le_add_left (Nat.mul_le_mul_left r (rise P C)) _)
  · have b := lower C (show P≤L/m+1 by omega) (show L/m+1≤p+1 by omega)
    have bal := Nat.div_add_mod L m
    rw [h,mul_comm m p] at bal
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ b)).trans
      (tilt (rise P C) (by omega) hr.le)

/-- Rounding the real ratio downward leaves a supporting integer wall. -/
private theorem round_wall {z t : ℝ} (hu : 0<u) (hv : 0<v) (hz : 0≤z)
    (ok : ∀ i j : ℕ, i*u+j*v≤W → (i:ℝ)+j*z ≤ (p:ℝ)+t) (m : ℕ) :
    wall W u v m ⌊(m:ℝ)*z⌋₊ ≤ p*m+⌊(m:ℝ)*t⌋₊ := by
  apply (wall_le_iff hu hv).mpr
  intro i j fit
  have x := mul_le_mul_of_nonneg_left (ok i j fit) (Nat.cast_nonneg m : (0:ℝ)≤m)
  have y := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hz))
    (Nat.cast_nonneg j : (0:ℝ)≤j)
  have g : (i:ℝ)*m+j*(⌊(m:ℝ)*z⌋₊:ℝ) < (p:ℝ)*m+⌊(m:ℝ)*t⌋₊+1 := by
    linarith only [x,y,Nat.lt_floor_add_one ((m:ℝ)*t)]
  have h : i*m+j*⌊(m:ℝ)*z⌋₊ < p*m+⌊(m:ℝ)*t⌋₊+1 := by exact_mod_cast g
  omega

private theorem grow (hu : 0<u) (hv : 0<v)
    (h : ∀ m z : ℕ, 0<m → k*z≤interpolate C m (wall W u v m z)) :
    RealDemand W u v k (hull (W/u) C) := by
  intro z p t hz ht lt ok
  let A := hull (W/u) C p
  let B := hull (W/u) C (p+1)
  let gap := k*z - ((1-t)*A+t*B)
  by_contra bad
  have pos : 0<gap := sub_pos.mpr (not_le.mp bad)
  obtain ⟨m,hm⟩ := exists_nat_gt ((k:ℝ)/gap)
  have mp : (0:ℝ)<m := (div_nonneg (Nat.cast_nonneg k) pos.le).trans_lt hm
  have nm : 0<m := by exact_mod_cast mp
  let s := ⌊(m:ℝ)*z⌋₊
  let r := ⌊(m:ℝ)*t⌋₊
  have hr : r<m := (Nat.floor_lt (mul_nonneg mp.le ht)).mpr (by
    simpa only [mul_one] using mul_lt_mul_of_pos_left lt mp)
  have bound := round_wall hu hv hz ok m
  have low : W/u≤wall W u v m s/m := by
    apply (Nat.le_div_iff_mul_le nm).mpr
    have fit : FitsInto W u v (wall W u v m s) m s := (wall_le_iff hu hv).mp le_rfl
    simpa using fit (W/u) 0 (by simpa using Nat.div_mul_le_self W u)
  have e : k*s ≤ (m-r)*A+r*B := (h m s nm).trans (larger C nm low bound hr)
  have f : (k:ℝ)*s ≤ ((m:ℝ)-r)*A+r*(B:ℝ) := by
    rw [← Nat.cast_sub hr.le]
    exact_mod_cast e
  have g : (A:ℝ) ≤ B := by exact_mod_cast (rise (p:=p) (W/u) C)
  have j : (r:ℝ) ≤ (m:ℝ)*t := Nat.floor_le (mul_nonneg mp.le ht)
  have i : (m:ℝ)*z ≤ (s:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have v₁ := mul_le_mul_of_nonneg_right j (sub_nonneg.mpr g)
  have v₂ := mul_le_mul_of_nonneg_left i (Nat.cast_nonneg k : (0:ℝ)≤k)
  have large := (div_lt_iff₀ pos).mp hm
  unfold gap at large
  linarith only [large,f,v₁,v₂]

private theorem restrict (hu : 0<u) (hv : 0<v) (h : RealDemand W u v k C)
    (m z : ℕ) (hm : 0<m) : k*z≤interpolate C m (wall W u v m z) := by
  let L := wall W u v m z
  let p := L/m
  let r := L%m
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have hr : r<m := Nat.mod_lt _ hm
  have fit : FitsInto W u v L m z := (wall_le_iff hu hv).mp le_rfl
  have ok (i j : ℕ) (f : i*u+j*v≤W) :
      (i:ℝ)+j*((z:ℝ)/m) ≤ (p:ℝ)+(r:ℝ)/m := by
    have e : i*m+j*z ≤ p*m+r := by
      rw [mul_comm p m]
      exact (fit i j f).trans (Nat.div_add_mod L m).symm.le
    have g : (i:ℝ)*m+j*(z:ℝ) ≤ (p:ℝ)*m+r := by exact_mod_cast e
    apply le_of_mul_le_mul_right _ mp
    rw [add_mul,add_mul,mul_assoc,div_mul_cancel₀ _ mp.ne',div_mul_cancel₀ _ mp.ne']
    exact g
  have e := h ((z:ℝ)/m) p ((r:ℝ)/m) (div_nonneg (Nat.cast_nonneg z) mp.le)
    (div_nonneg (Nat.cast_nonneg r) mp.le)
    ((div_lt_one mp).mpr (by exact_mod_cast hr)) ok
  have g := mul_le_mul_of_nonneg_right e mp.le
  rw [mul_assoc,div_mul_cancel₀ _ mp.ne',add_mul,mul_right_comm _ (C p:ℝ),
    mul_right_comm _ (C (p+1):ℝ),sub_mul,one_mul,div_mul_cancel₀ _ mp.ne',
    ← Nat.cast_sub hr.le] at g
  change k*z ≤ (m-r)*C p+r*C (p+1)
  exact_mod_cast g

/-- The existence of tables for all real scales is equivalent to the
integer-arithmetic condition testing only rational scales. -/
theorem real_iff (hu : 0<u) (hv : 0<v) :
    RealTable W H u v k l ↔ Table W H u v k l := by
  constructor
  · rintro ⟨C,D,b,x,y⟩
    exact ⟨C,D,b,restrict hu hv x,restrict hu hv y⟩
  · rintro ⟨C,D,b,x,y⟩
    exact ⟨_,_,fun _ _ hp hq => preserve b hp hq,grow hu hv x,grow hu hv y⟩

theorem real_tables (hu : 0<u) (hv : 0<v) (pack : RealPacks W H u v n) :
    ∃ k l, k+l=n ∧ k≤W/v*(H/u) ∧ l≤W/u*(H/v) ∧
      RealTable W H u v k l ∧ RealTable W H v u l k := by
  obtain ⟨k,l,t,h,x,y⟩ := tables hu hv pack
  exact ⟨k,l,t,(h.caps hu hv).1,(h.caps hu hv).2,(real_iff hu hv).mpr x,(real_iff hv hu).mpr y⟩

#print axioms real_iff
#print axioms real_tables
end PalletLoading.Support.Sampling
