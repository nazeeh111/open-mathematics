import Std

/-!
Clock-rectangle implication for one spare period. The input is a table
of sampled comparisons with two movement logs. See the accompanying
description for the relationship with a physical strip.
-/

namespace PalletLoading.ClockBarrier

def Drop (z : Nat → Nat → Prop) (i j : Nat) : Prop :=
  z i j ∧ ¬z i (j+1)

def flip (z : Nat → Nat → Prop) : Nat → Nat → Prop := fun i j => z j i

/-- One retained phase per run. -/
structure Increments (p n : Nat) (u : Nat → Nat) : Prop where
  rise : ∀ i, i < n → u i < u (i+1)
  short : ∀ i, i < n → u (i+1) < u i + p

/-- One axis of the marker log, transposed for the other orientation.
    x is elapsed time in the other status, y in this one.
    The rank value counts retained letters already passed.
    A forward crossing of letter j must occur at the listed y phase. -/
structure Axis (p h w : Nat) (r s : Nat → Nat) (z : Nat → Nat → Prop) where
  x : Nat → Nat
  y : Nat → Nat
  rank : Nat → Nat
  active : Nat → Prop
  balance : ∀ t, x t + y t = t
  monoX : ∀ t u, t ≤ u → x t ≤ x u
  monoY : ∀ t u, t ≤ u → y t ≤ y u
  still : ∀ t, active t → x (t+1) = x t
  crossing : ∀ t j, j ≤ w → rank t ≤ j → j < rank (t+1) →
    y (t+1) % p = s j % p
  cover : ∀ i j t, i ≤ h → j < w → Drop z i j →
    t < r i + s j → r i + s (j+1) ≤ t+p →
    active t ∧ x t % p = r i % p ∧ rank t = j+1

/-- Matching end residues force a nondecreasing clock to pay a whole step. -/
theorem step {p x y i j : Nat} (h : x ≤ y) (short : j < i+p)
    (hi : x % p = i % p) (hj : y % p = j % p) : x+j ≤ y+i := by
  have e : (x+j)%p = (y+i)%p := by
    rw [Nat.add_mod x, Nat.add_mod y, hi, hj, Nat.add_comm (i%p)]
  have a := Nat.mod_add_div (x+j) p
  have b := Nat.mod_add_div (y+i) p
  by_cases q : (x+j)/p ≤ (y+i)/p
  · have d := Nat.mul_le_mul_left p q
    omega
  · have d := Nat.mul_le_mul_left p (show (y+i)/p+1 ≤ (x+j)/p by omega)
    rw [Nat.mul_add, Nat.mul_one] at d
    omega

theorem crossing_time (k : Nat → Nat) (x y m : Nat) (xy : x ≤ y)
    (u : k x ≤ m) (v : m < k y) :
    ∃ t, x ≤ t ∧ t < y ∧ k t ≤ m ∧ m < k (t+1) := by
  induction y with
  | zero =>
    have : x = 0 := by omega
    subst x
    omega
  | succ y ih =>
    have h : x ≤ y := by
      by_cases hx : x = y+1
      · subst x
        omega
      · omega
    by_cases d : m < k y
    · obtain ⟨t,t0,t1,t2,t3⟩ := ih h d
      exact ⟨t,t0,by omega,t2,t3⟩
    · exact ⟨y,h,by omega,by omega,v⟩

variable {p h w : Nat} {u v : Nat → Nat} {z : Nat → Nat → Prop}

/-- First passages add their delays even for a walk that backtracks. -/
theorem first_passages (a : Axis p h w u v z) (sv : Increments p w v)
    (x j : Nat) (start : a.rank x = j+1) (res : a.y (x+1) % p = v j % p)
    (l : Nat) (jl : j ≤ l) (lw : l ≤ w) (y : Nat) (xy : x ≤ y)
    (finish : l < a.rank y) :
    ∃ c, a.y (x+1) ≤ c ∧ c ≤ a.y (max (x+1) y) ∧ c%p = v l%p ∧
      a.y (x+1) + v l ≤ c + v j := by
  induction l generalizing y with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact ⟨_,Nat.le_refl _,a.monoY _ _ (by omega),res,Nat.le_refl _⟩
  | succ l ih =>
    by_cases d : j = l+1
    · subst j
      exact ⟨_,Nat.le_refl _,a.monoY _ _ (by omega),res,Nat.le_refl _⟩
    have j0 : j ≤ l := by omega
    obtain ⟨t,t0,t1,t2,t3⟩ :=
      crossing_time a.rank x y (l+1) xy (by omega) finish
    have e := a.crossing t (l+1) lw t2 t3
    have e1 := sv.short l (by omega)
    have low : l < a.rank t := by
      by_cases d1 : a.rank t ≤ l
      · have e0 := a.crossing t l (by omega) d1 (by omega)
        have d2 := step (Nat.le_refl (a.y (t+1))) e1 e0 e
        have e2 := sv.rise l (by omega)
        omega
      · omega
    obtain ⟨c,c0,c1,c2,c3⟩ := ih j0 (by omega) t t0 low
    have d1 := a.monoY (max (x+1) t) (t+1) (by omega)
    have d2 := step (Nat.le_trans c1 d1) e1 c2 e
    exact ⟨a.y (t+1),by omega,a.monoY _ _ (by omega),e,by omega⟩

theorem shifted_residue {x y a b : Nat}
    (eq : x+y = a+b) (res : x%p = a%p) : y%p = b%p := by
  have X := Nat.mod_add_div x p
  have A := Nat.mod_add_div a p
  have E : y + p * (x/p) = b + p * (a/p) := by omega
  have Z := congrArg (·%p) E
  simpa only [Nat.add_mul_mod_self_left] using Z

theorem incr_mono (sv : Increments p w v) (j l : Nat) (jl : j ≤ l) (lw : l ≤ w) :
    v j ≤ v l := by
  induction l with
  | zero =>
    have : j = 0 := by omega
    subst j
    omega
  | succ l ih =>
    by_cases e : j = l+1
    · subst j
      omega
    have d := ih (by omega) (by omega)
    have f := sv.rise l (by omega)
    omega

/-- Two drops in neighboring rows cannot be aligned or shifted to the right. -/
theorem no_parallel (a : Axis p h w u v z) (su : Increments p h u)
    (sv : Increments p w v) (base : ∀ i, i ≤ h → 0 < u i)
    (i j l : Nat) (ih : i < h) (jl : j ≤ l) (lw : l < w)
    (A : Drop z i j) (B : Drop z (i+1) l) : False := by
  let x := u i + v j - 1
  let y := u (i+1) + v l - 1
  have iu := su.rise i ih
  have is := su.short i ih
  have vb := base i (by omega)
  have vs := sv.short j (by omega)
  have vt := sv.short l lw
  have vm := incr_mono sv j l jl (by omega)
  have xy : x+1 ≤ y := by unfold x y; omega
  obtain ⟨ax,rx,kx⟩ := a.cover i j x (by omega) (by omega) A
    (by unfold x; omega) (by unfold x; omega)
  obtain ⟨_,ry,ky⟩ := a.cover (i+1) l y (by omega) lw B
    (by unfold y; omega) (by unfold y; omega)
  have sx := a.still x ax
  have xd := a.balance (x+1)
  have yd := a.balance y
  have ex : a.x (x+1)%p = u i%p := by rw [sx]; exact rx
  have ey : a.y (x+1)%p = v j%p := shifted_residue
    (by rw [xd]; unfold x; omega) ex
  have t := step (a.monoX _ _ xy) is ex ry
  obtain ⟨c,_,c1,_,c3⟩ := first_passages a sv x j kx ey l jl
    (by omega) y (by omega) (by omega)
  rw [Nat.max_eq_right xy] at c1
  have Y : y+1 = u (i+1) + v l := by unfold y; omega
  have X : x+1 = u i + v j := by unfold x; omega
  omega

/-- The two directions refer to the same unit column and cannot
    simultaneously have an active marker. -/
structure Table (p h w : Nat) (u v : Nat → Nat) (z : Nat → Nat → Prop) where
  rows : Increments p h u
  cols : Increments p w v
  positive : ∀ i, i ≤ h → 0 < u i
  positive' : ∀ j, j ≤ w → 0 < v j
  offset : ∀ i j, i ≤ h → j ≤ w → p ≤ u i + v j
  along : Axis p h w u v z
  across : Axis p w h v u (flip z)
  exclusive : ∀ t, along.active t → across.active t → False

def Table.transpose (t : Table p h w u v z) : Table p w h v u (flip z) where
  rows := t.cols
  cols := t.rows
  positive := t.positive'
  positive' := t.positive
  offset i j hi hj := by rw [Nat.add_comm]; exact t.offset j i hj hi
  along := t.across
  across := t.along
  exclusive a x y := t.exclusive a y x

theorem square (t : Table p h w u v z) (i j : Nat) (ih : i < h)
    (jw : j < w) (start : z i j) : z (i+1) (j+1) := by
  classical
  by_cases d : z (i+1) (j+1)
  · exact d
  exfalso
  have hu := t.rows.short i ih
  have hv := t.cols.short j jw
  by_cases q : z i (j+1)
  · by_cases r : z (i+1) j
    · let c := u (i+1) + v (j+1) - p
      have hc := t.offset (i+1) (j+1) ih jw
      have x := t.along.cover (i+1) j c ih jw ⟨r,d⟩
        (by unfold c;omega) (by unfold c;omega)
      have y := t.across.cover (j+1) i c jw ih ⟨q,d⟩
        (by unfold c;omega) (by unfold c;omega)
      exact t.exclusive c x.1 y.1
    · exact no_parallel t.across t.cols t.rows t.positive' j i i jw
        (Nat.le_refl _) ih ⟨start,r⟩ ⟨q,d⟩
  · by_cases r : z (i+1) j
    · exact no_parallel t.along t.rows t.cols t.positive i j j ih
        (Nat.le_refl _) jw ⟨start,q⟩ ⟨r,d⟩
    · let c := u i + v j - 1
      have hc := t.positive i (by omega)
      have x := t.along.cover i j c (by omega) jw ⟨start,q⟩
        (by unfold c;omega) (by unfold c;omega)
      have y := t.across.cover j i c (by omega) ih ⟨start,r⟩
        (by unfold c;omega) (by unfold c;omega)
      exact t.exclusive c x.1 y.1

theorem find_drop (i j l : Nat) (jl : j ≤ l) (A : z i j) (B : ¬ z i l) :
    ∃ k, j ≤ k ∧ k < l ∧ Drop z i k := by
  induction l with
  | zero =>
    have e : j = 0 := by omega
    exact False.elim (B (e ▸ A))
  | succ l ih =>
    by_cases d : z i l
    · have aux : j ≤ l := by
        by_cases e : j = l+1
        · exact False.elim (B (e ▸ A))
        · omega
      exact ⟨l,aux,Nat.lt_succ_self l,d,B⟩
    · have aux : j ≤ l := by
        by_cases e : j = l+1
        · exact False.elim (B (e ▸ A))
        · omega
      obtain ⟨k,k0,k1,k2⟩ := ih aux d
      exact ⟨k,k0,by omega,k2⟩

theorem strip (t : Table p h w u v z) (i j k : Nat) (ih : i < h)
    (jk : j < k) (kw : k ≤ w) (start : z i j) : z (i+1) k := by
  by_cases d : z (i+1) k
  · exact d
  exfalso
  have last : ¬z i (k-1) := by
    intro e
    have y := square t i (k-1) ih (by omega) e
    rw [show k - 1 + 1 = k by omega] at y
    exact d y
  obtain ⟨l,_,l1,l2⟩ := find_drop i j (k-1) (by omega) start last
  have arrival := square t i l ih (by omega) l2.1
  obtain ⟨m,m0,m1,m2⟩ := find_drop (i+1) (l+1) k (by omega) arrival d
  exact no_parallel t.along t.rows t.cols t.positive i l m ih
    (by omega) (by omega) l2 m2

/-- Sampled true comparisons propagate across every strict subrectangle. -/
theorem rectangle (t : Table p h w u v z) (i j k l : Nat)
    (ik : i < k) (jl : j < l) (kh : k ≤ h) (lw : l ≤ w)
    (start : z i j) : z k l := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    by_cases r : i = k
    · subst k
      exact strip t i j l kh jl lw start
    by_cases c : j+1 = l
    · subst l
      exact strip t.transpose j i (k+1) lw ik kh start
    have a := ih (l-1) (by omega) (by omega) (by omega) (by omega)
    exact strip t k (l-1) l kh (by omega) lw a

/-- With a left true and right false comparison the end clock must fit. -/
theorem delay (t : Table p h w u v z) (i j k l D : Nat)
    (ik : i < k) (jl : j < l) (kh : k ≤ h) (lw : l ≤ w)
    (start : z i j) (stop : D < u k + v l → ¬z k l) :
    u k + v l ≤ D := by
  by_cases d : D < u k + v l
  · exact False.elim (stop d (rectangle t i j k l ik jl kh lw start))
  · omega

end PalletLoading.ClockBarrier
