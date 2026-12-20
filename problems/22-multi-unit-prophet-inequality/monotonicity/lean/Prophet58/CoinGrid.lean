import Prophet58.BulkClock
import Mathlib.Algebra.Order.Floor.Semiring

/-! Rounding the rejection child down to the grid preserves the
order and changes its grid index by at most one per step. -/
namespace Prophet58.Coin
noncomputable section

variable {m : ℕ} {x y : ℝ}

theorem feedback_range (h : 0 ≤ x) (u : x ≤ (m:ℝ)+2) :
    0 ≤ feedback m x ∧ x ≤ 1+feedback m x := by
  obtain ⟨s,hs,_,e⟩ := Pair.chart m h u
  exact ⟨by rw [e]; exact (pass_range m hs).1,sub_nonneg.mp (Pair.jump h u)⟩

theorem feedback_lt (h : 0 < x) (u : x ≤ (m:ℝ)+2) : feedback m x < x := by
  obtain ⟨s,hs,f,e⟩ := Pair.chart m h.le u
  have v : 0 < s^(m+1) := pos_of_mul_pos_right (f ▸ h : 0 < ((m:ℝ)+2)*s^(m+1))
    (by positivity)
  have w := mul_le_of_le_one_right v.le hs.2
  rw [e,f,pow_succ s (m+1)]
  linarith only [mul_le_mul_of_nonneg_left w (show (0:ℝ) ≤ m+1 by positivity),v]

theorem feedback_order (h : 0 ≤ x) (e : x ≤ y) (u : y ≤ (m:ℝ)+2) :
    feedback m x ≤ feedback m y ∧ feedback m y-feedback m x ≤ y-x := by
  obtain ⟨r,hr,a,b⟩ := Pair.chart m h (e.trans u)
  obtain ⟨s,hs,c,d⟩ := Pair.chart m (h.trans e) u
  have q : r ≤ s := by
    apply Bulk.take_inc m hs.1
    rw [a,c] at e
    exact e
  have t := Bulk.jump_anti m hr hs q
  unfold Bulk.jump passMass takeMass at t
  rw [b,d,a,c]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 q _) (by positivity),
    by linarith only [t]⟩

structure Grid (m : ℕ) where
  N : ℕ
  δ : ℝ
  L : ℕ → ℕ
  hp : 0 < δ
  last : (N:ℝ)*δ=m+2
  lag : ∀ i, L (i+1) ≤ i
  order : ∀ i, i < N → L i ≤ L (i+1) ∧ L (i+1) ≤ L i+1
  lower : ∀ i, i ≤ N → (L i:ℝ)*δ ≤ feedback m (i*δ)
  upper : ∀ i, i ≤ N → feedback m (i*δ) ≤ (L i:ℝ)*δ+δ
  jump : ∀ i, i < N → ((i:ℝ)+1)*δ ≤ 1+(L (i+1):ℝ)*δ

theorem grid_exists (m : ℕ) {R : ℕ} (hR : 0 < R) :
    ∃ G : Grid m, G.δ = 1/R := by
  let δ : ℝ := 1/R
  have hp : 0 < δ := by unfold δ; positivity
  let N := (m+2)*R
  have last : (N:ℝ)*δ=m+2 := by unfold N δ;push_cast;field_simp
  let f := fun i : ℕ => feedback m (i*δ)
  let L := fun i : ℕ => min (i-1) ⌊f i/δ⌋₊
  have U (i : ℕ) (h : i ≤ N) : (i:ℝ)*δ ≤ m+2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hp.le).trans_eq last
  have A (i : ℕ) (h : i ≤ N) :
      (L i:ℝ)*δ ≤ f i ∧ f i < (L i:ℝ)*δ + δ := by
    have e : L i = ⌊f i/δ⌋₊ := by
      unfold L
      cases i with
      | zero => simp [f,feedback_zero]
      | succ i =>
        apply min_eq_right
        have hn : 0 ≤ f (i+1) := (feedback_range (by positivity) (U _ h)).1
        have b : (⌊f (i+1)/δ⌋₊:ℝ) < ((i+1:ℕ):ℝ) :=
          (Nat.floor_le (div_nonneg hn hp.le)).trans_lt
            ((div_lt_iff₀ hp).mpr (feedback_lt (by positivity) (U _ h)))
        have v := Nat.cast_lt.mp b
        omega
    rw [e]
    have hn : 0 ≤ f i := (feedback_range (by positivity) (U i h)).1
    refine ⟨(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hn hp.le)),?_⟩
    simpa only [add_mul,one_mul] using
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (f i/δ))
  refine ⟨⟨N,δ,L,hp,last,?_,?_,fun i h => (A i h).1,
    fun i h => (A i h).2.le,?_⟩,rfl⟩
  · intro i
    exact (min_le_left _ _).trans (by omega)
  · intro i h
    have a := A i h.le
    have b := A (i+1) h
    have e : (i:ℝ)*δ ≤ ((i+1:ℕ):ℝ)*δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp.le
    have w : f i ≤ f (i+1) ∧ f (i+1)-f i ≤ ((i+1:ℕ):ℝ)*δ-i*δ :=
      feedback_order (by positivity) e (U _ h)
    rw [Nat.cast_succ,add_mul,one_mul] at w
    constructor
    · have d : (L i:ℝ)*δ < ((L (i+1)+1:ℕ):ℝ)*δ := by
        rw [Nat.cast_succ,add_mul,one_mul]
        linarith only [a.1,b.2,w.1]
      exact Nat.le_of_lt_succ (Nat.cast_lt.mp (lt_of_mul_lt_mul_right d hp.le))
    · have d : (L (i+1):ℝ)*δ < ((L i+1+1:ℕ):ℝ)*δ := by
        push_cast
        linarith only [a.2,b.1,w.2]
      exact Nat.le_of_lt_succ (Nat.cast_lt.mp (lt_of_mul_lt_mul_right d hp.le))
  · intro i h
    have b : ((i+1:ℕ):ℝ)*δ ≤ 1+f (i+1) :=
      (feedback_range (by positivity) (U _ h)).2
    have v : (R:ℝ)*δ=1 := by unfold δ; field_simp
    have a : ((i+1:ℕ):ℝ)*δ < ((R+L (i+1)+1:ℕ):ℝ)*δ := by
      rw [Nat.cast_succ (R+_),Nat.cast_add R,add_mul,add_mul]
      linarith only [b,v,(A (i+1) h).2]
    have u := Nat.le_of_lt_succ (Nat.cast_lt.mp (lt_of_mul_lt_mul_right a hp.le))
    have q := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) hp.le
    rw [Nat.cast_succ,Nat.cast_add,add_mul _ _ δ] at q
    linarith only [q,v]

end
end Prophet58.Coin
