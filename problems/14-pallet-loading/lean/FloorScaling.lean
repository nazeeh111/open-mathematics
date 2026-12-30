import FrameRegions

/-! Scale every coordinate and every length by the same nonnegative real
factor, and round down. This preserves all walls and every individual
separation inequality. For a rational scale the resulting dimensions
are computed entirely by natural-number arithmetic. -/

namespace PalletLoading.Scaling
open AxisChange

variable {A B a b n p q : ℕ}

/-- The gap between the two endpoints can never become smaller than
the rounded length of the intervening segment. -/
theorem step {s x w y : ℝ} (hs : 0≤s) (hx : 0≤x) (hw : 0≤w) (fit : x+w≤y) :
    ⌊s*x⌋₊+⌊s*w⌋₊ ≤ ⌊s*y⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_add]
  refine (add_le_add (Nat.floor_le (mul_nonneg hs hx))
    (Nat.floor_le (mul_nonneg hs hw))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left fit hs

/-- This proof floors the scaled real coordinates themselves. It does
not insert a preliminary rounding of the original positions. -/
theorem transport {s : ℝ} (hs : 0≤s) (pack : RealPacks A B a b n) :
    RealPacks ⌊s*A⌋₊ ⌊s*B⌋₊ ⌊s*a⌋₊ ⌊s*b⌋₊ n := by
  obtain ⟨w,h,shape,x,y,fit,sep⟩ := pack
  have orient (i : Fin n) : ((w i:ℝ)=a ∧ (h i:ℝ)=b) ∨ ((w i:ℝ)=b ∧ (h i:ℝ)=a) := by
    rcases shape i with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v]
  have dims (i : Fin n) : 0≤(w i:ℝ) ∧ 0≤(h i:ℝ) := by
    rcases orient i with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;>
      exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  have inside (i : Fin n) :
      0≤x i ∧ 0≤y i ∧ x i+(w i:ℝ)≤A ∧ y i+(h i:ℝ)≤B := by
    simpa only [Int.cast_zero,Int.cast_natCast] using fit i
  apply real_iff_nat.mpr
  refine ⟨fun i => ⌊s*(w i:ℝ)⌋₊,fun i => ⌊s*(h i:ℝ)⌋₊,
    fun i => ⌊s*x i⌋₊,fun i => ⌊s*y i⌋₊,?_,?_,?_⟩
  · intro i
    rcases orient i with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v]
  · intro i
    obtain ⟨hx,hy,wx,wy⟩ := inside i
    exact ⟨step hs hx (dims i).1 wx,step hs hy (dims i).2 wy⟩
  · intro i j ne
    exact (sep i j ne).imp (step hs (inside i).1 (dims i).1)
      (Or.imp (step hs (inside j).1 (dims j).1)
        (Or.imp (step hs (inside i).2.1 (dims i).2) (step hs (inside j).2.1 (dims j).2)))

theorem rational (p : ℕ) (hq : 0<q) (pack : RealPacks A B a b n) :
    RealPacks (p*A/q) (p*B/q) (p*a/q) (p*b/q) n := by
  have pos : (0:ℝ)<q := by exact_mod_cast hq
  have go := transport (s:=(p:ℝ)/q) (div_nonneg (Nat.cast_nonneg _) pos.le) pack
  have down (m : ℕ) : ⌊((p:ℝ)/q)*m⌋₊=p*m/q := by
    rw [div_mul_eq_mul_div,← Nat.cast_mul,Nat.floor_div_eq_div]
  simpa only [down] using go

/-- The very same scale preserves every pair of fitting multiplicities
on either wall. No bound on either multiplicity is assumed. -/
theorem profiles (A a b p : ℕ) (hq : 0<q) :
    FitsInto A a b (p*A/q) (p*a/q) (p*b/q) := by
  intro i j room
  apply (Nat.le_div_iff_mul_le hq).mpr
  calc
    _ = i*(p*a/q*q)+j*(p*b/q*q) := by ring
    _ ≤ i*(p*a)+j*(p*b) := Nat.add_le_add
      (Nat.mul_le_mul_left i (Nat.div_mul_le_self _ _))
      (Nat.mul_le_mul_left j (Nat.div_mul_le_self _ _))
    _ = p*(i*a+j*b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left p room

/-- A scaled area upper bound in integer arithmetic. -/
theorem area (p : ℕ) (hq : 0<q) (pack : RealPacks A B a b n) :
    n*((p*a/q)*(p*b/q))≤(p*A/q)*(p*B/q) := by
  by_cases hb : 0<p*b/q
  · have := Regions.upper (rational p hq pack) hb
    omega
  · rw [Nat.eq_zero_of_le_zero (le_of_not_gt hb),mul_zero,mul_zero]
    exact Nat.zero_le _

/-- The exact one-way scaled inequality with the modular loss retained. -/
theorem with_bar (p : ℕ) (hq : 0<q) (hb : 0<p*b/q) (pack : RealPacks A B a b n) :
    n*((p*a/q)*(p*b/q))+Lines.bar (p*A/q) (p*B/q) (p*b/q) ≤ (p*A/q)*(p*B/q) :=
  Regions.upper (rational p hq pack) hb

#print axioms step
#print axioms transport
#print axioms rational
#print axioms profiles
#print axioms area
#print axioms with_bar
end PalletLoading.Scaling
