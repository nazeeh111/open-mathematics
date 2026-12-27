import GridSweep

/-! Returning across several steps in one period. The two end strips
use vertical tiles. Every middle column is a width-b grid. -/
namespace PalletLoading.Staggered

variable {W a b n d c v u w : ℕ} {f g L R : ℕ → ℕ}

theorem sky_height (n v d i : ℕ) (L : ℕ → ℕ) :
    ∃ j≤n, sky n v d L i = v+j*d := by
  induction n generalizing v L with
  | zero => exact ⟨0,le_refl _,by simp [sky]⟩
  | succ n ih =>
    rw [sky]
    split_ifs
    · obtain ⟨j,h,e⟩ := ih (v+d) (tail L)
      exact ⟨j+1,by omega,by rw [e,Nat.succ_mul];omega⟩
    exact ⟨0,by omega,by simp⟩

theorem sky_below {x : ℕ} (small : ∀ j, j<n → x < L j) :
    sky n v d L x = v+n*d := by
  induction n generalizing v L with
  | zero => simp [sky]
  | succ n ih =>
    rw [sky,if_pos (small 0 (by omega))]
    rw [ih (L:=tail L) (fun j hj => small (j+1) (by omega)),Nat.succ_mul]
    omega

theorem sky_above {x : ℕ} (big : ∀ j, j<n → L j ≤ x) :
    sky n v d L x = v := by
  cases n with
  | zero => rfl
  | succ n => simp only [sky,if_neg (not_lt.mpr (big 0 (by omega)))]

def Steps (n b u w : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ j, j<n → u ≤ L j ∧ L j ≤ w ∧ b ∣ L j-u

theorem Steps.flat (st : Steps n b u w L) (k i : ℕ)
    (lo : u+k*b ≤ i) (hi : i < u+(k+1)*b) :
    sky n v d L i = sky n v d L (u+k*b) := by
  induction n generalizing L v with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,_,z,hz⟩ := st 0 (by omega)
    rw [Nat.mul_comm] at hz
    have align : i < L 0 ↔ u+k*b < L 0 := by
      refine ⟨lt_of_le_of_lt lo,?_⟩
      intro lt
      by_cases e : z≤k
      · have := Nat.mul_le_mul_right b e
        omega
      have := Nat.mul_le_mul_right b (show k+1≤z by omega)
      omega
    simp only [sky,align]
    split_ifs
    · exact ih (L:=tail L) (fun j hj => st (j+1) (by omega))
    rfl

/-- Replace a succession of columns of equal width b. -/
theorem Front.columns (p : Front W a b f c) (k : ℕ)
    (room : u+k*b≤W)
    (old : ∀ j, j<k → ∀ i, u+j*b≤i → i<u+(j+1)*b → f i=f (u+j*b))
    (new : ∀ j, j<k → ∀ i, u+j*b≤i → i<u+(j+1)*b → g i=g (u+j*b))
    (rise : ∀ j, j<k → f (u+j*b) ≤ g (u+j*b) ∧ a ∣ g (u+j*b)-f (u+j*b)) :
    Front W a b (fun i => if u≤i ∧ i<u+k*b then g i else f i) c := by
  induction k with
  | zero =>
    apply p.change
    intro i _
    simp only [zero_mul,add_zero,if_neg (show ¬(u≤i ∧ i<u) by omega)]
  | succ k ih =>
    have sub : k*b ≤ (k+1)*b := Nat.mul_le_mul_right b (Nat.le_succ k)
    have hp := ih (by omega)
      (fun j hj => old j (by omega)) (fun j hj => new j (by omega))
      (fun j hj => rise j (by omega))
    obtain ⟨le,dv⟩ := rise k (by omega)
    refine hp.grid (x:=u+k*b) (z:=u+(k+1)*b) (y:=f (u+k*b))
      (h:=g (u+k*b)-f (u+k*b)) ?_ (Or.inr ⟨?_,dv⟩)
    · refine ⟨by omega,room,?_,?_⟩
      · intro i _ l r
        simp only [if_neg (show ¬(u≤i ∧ i<u+k*b) by omega),
          if_pos (show u≤i ∧ i<u+(k+1)*b by omega),old k (by omega) i l r,
          new k (by omega) i l r,Nat.add_sub_of_le le,and_self]
      intro i _ o
      split_ifs <;> first | rfl | omega
    · rw [Nat.succ_mul,Nat.add_sub_add_left,Nat.add_sub_cancel_left]

theorem reset (p : Front W a b (sky n v (d*a) L) c)
    (room : n*d ≤ b) (start : u≤w) (stop : w≤W)
    (dl : a ∣ u) (dr : a ∣ W-w) (mid : b ∣ w-u)
    (left : Steps n b u w L) (right : Steps n b u w R) :
    Front W a b (sky n (v+a*b) (d*a) R) c := by
  let f := sky n v (d*a) L
  let g := sky n (v+a*b) (d*a) R
  let F (i : ℕ) := if i < u then g i else f i
  have fixed (i : ℕ) (l : i<u) :
      f i = v+n*(d*a) ∧ g i = v+n*(d*a)+a*b := by
    have e : ∀ j, j<n → i<L j := fun j hj => l.trans_le (left _ hj).1
    have t : ∀ j, j<n → i<R j := fun j hj => l.trans_le (right _ hj).1
    constructor
    · exact sky_below e
    · dsimp only [g]
      rw [sky_below t]
      ring
  have bottom : Raise W f F 0 u (v+n*(d*a)) (a*b) := by
    refine ⟨by omega,by omega,?_,?_⟩
    · intro i _ _ l
      simp only [F,if_pos l]
      exact fixed i l
    · intro i _ o
      exact if_neg (by omega)
  have low := p.grid bottom (Or.inl ⟨by simpa using dl,dvd_mul_left _ _⟩)
  obtain ⟨k,hk⟩ := mid
  rw [Nat.mul_comm] at hk
  have edge : u+k*b=w := by omega
  have q : ∀ j, j<k → F (u+j*b) = f (u+j*b) := by
    intro j _
    exact if_neg (by omega)
  have doneCols : Front W a b (fun i => if u≤i ∧ i<u+k*b then g i else F i) c := by
    refine low.columns k (by omega) ?_ ?_ ?_
    · intro j hj i l r
      rw [q j hj,show F i = f i by exact if_neg (by omega)]
      exact left.flat j i l r
    · intro j _ i l r
      exact right.flat j i l r
    · intro j hj
      rw [q j hj]
      obtain ⟨i,hi,fi⟩ := sky_height n v (d*a) (u+j*b) L
      obtain ⟨z,_,gz⟩ := sky_height n (v+a*b) (d*a) (u+j*b) R
      dsimp only [f,g]
      rw [fi,gz]
      have small := Nat.mul_le_mul_right a ((Nat.mul_le_mul_right d hi).trans room)
      rw [Nat.mul_assoc,Nat.mul_comm b] at small
      refine ⟨by omega,?_⟩
      rw [Nat.add_assoc,Nat.add_sub_add_left]
      exact Nat.dvd_sub (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
        (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  refine doneCols.grid (x:=w) (z:=W) (y:=v) (h:=a*b) ?_ (Or.inl ⟨dr,dvd_mul_left _ _⟩)
  refine ⟨stop,le_refl _,?_,?_⟩
  · intro i _ l _
    have e : ∀ j, j<n → L j≤i := fun j hj => (left _ hj).2.1.trans l
    have t : ∀ j, j<n → R j≤i := fun j hj => (right _ hj).2.1.trans l
    simp only [if_neg (show ¬(u≤i ∧ i<u+k*b) by omega),
      F,if_neg (show ¬i<u by omega),f,sky_above e,sky_above t,and_self]
  · intro i hi o
    by_cases t : i<u
    · simp only [if_neg (show ¬(u≤i ∧ i<u+k*b) by omega),F,if_pos t,g]
    simp only [if_pos (show u≤i ∧ i<u+k*b by omega),g]

#print axioms reset
end PalletLoading.Staggered
