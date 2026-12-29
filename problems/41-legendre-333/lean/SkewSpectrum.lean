import Legendre

/-!
Two mixed Fourier magnitudes of a skew word.  The input is the
integer coefficient form of equality after taking square roots in
the cyclotomic fields. The first sign has already been chosen by
reversal. The second sign is forced. What can still change lies in
whole constant columns. With the last column test, uniqueness follows.
-/
namespace Legendre.SkewSpectrum
open Finset

abbrev R := ZMod 9
abbrev J := ZMod 37
abbrev Grid := R → J → ℤ

def row (u : Grid) (r : R) : ℤ := ∑ j, u r j
def col (u : Grid) (j : J) : ℤ := ∑ r, u r j
def tr (u : Grid) (r : R) (j : J) : ℤ := u r j + u (r+3) j + u (r+6) j
def block (u : Grid) (r : R) : ℤ := ∑ j, tr u r j

structure Bounds (u : Grid) : Prop where
  energy : ∑ r, row u r ^ 2 ≤ 594
  center : block u 0 = 0
  limit : ∀ r, -11 ≤ block u r ∧ block u r ≤ 11
  unit : ¬3 ∣ block u 1

def high (u v : Grid) : Prop :=
  ∀ r j, (u r j - v r j) - (u r 0 - v r 0) =
    (u (r+3) j - v (r+3) j) - (u (r+3) 0 - v (r+3) 0)

def low (u v : Grid) (e : ℤ) : Prop :=
  ∀ r j, (tr u r j - e * tr v r j) - (tr u r 0 - e * tr v r 0) =
    (tr u 0 j - e * tr v 0 j) - (tr u 0 0 - e * tr v 0 0)

theorem band {u : Grid} (a : Bounds u) (r : R) :
    -34 ≤ row u r - row u (r+3) ∧ row u r - row u (r+3) ≤ 34 := by
  have ne : r ≠ r+3 := by
    have z : (3:R) ≠ 0 := by decide
    exact fun h => z (add_left_cancel (show r+3 = r+0 by rw [← h, add_zero]))
  have k : row u r ^ 2 + row u (r+3) ^ 2 ≤ 594 := by
    have s : ∑ i ∈ ({r,r+3} : Finset R), row u i ^ 2 ≤ ∑ i, row u i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    simpa [ne] using s.trans a.energy
  have b : (row u r - row u (r+3))^2 ≤ 1188 := by
    nlinarith [sq_nonneg (row u r + row u (r+3))]
  constructor
  · by_contra h
    have p : row u r - row u (r+3) ≤ -35 := by omega
    nlinarith
  · by_contra h
    have p : row u r - row u (r+3) ≥ 35 := by omega
    nlinarith

theorem repeats {u v : Grid} (a : Bounds u) (b : Bounds v)
    (odd : ∀ r j, 2 ∣ u r j - v r j) (p : high u v) (r : R) (j : J) :
    u r j - v r j = u (r+3) j - v (r+3) j := by
  have e : (row u r - row v r) - (row u (r+3) - row v (r+3)) =
      37 * ((u r 0 - v r 0) - (u (r+3) 0 - v (r+3) 0)) := by
    unfold row
    simp only [← sum_sub_distrib]
    calc
      _ = ∑ _ : J, ((u r 0 - v r 0) - (u (r+3) 0 - v (r+3) 0)) := by
        apply sum_congr rfl
        intro k _
        have h := p r k
        omega
      _ = _ := by simp [sum_const, ZMod.card, nsmul_eq_mul, mul_sub]
  have x := p r j
  have a₁ := band a r
  have b₁ := band b r
  have c := odd r 0
  have d := odd (r+3) 0
  omega

theorem times_three {u v : Grid} (a : Bounds u) (b : Bounds v)
    (odd : ∀ r j, 2 ∣ u r j - v r j) (p : high u v) (r : R) (j : J) :
    tr u r j - tr v r j = 3*(u r j - v r j) := by
  have h := repeats a b odd p r j
  have g := repeats a b odd p (r+3) j
  rw [add_assoc, show (3:R)+3=6 by decide] at g
  unfold tr
  omega

theorem totals {u v : Grid} (a : Bounds u) (b : Bounds v)
    {e : ℤ} (sgn : e=1 ∨ e= -1) (h : low u v e) (r : R) :
    block u r = e * block v r ∧
    tr u r 0 - e * tr v r 0 = tr u 0 0 - e * tr v 0 0 := by
  have g : (block u r - e * block v r) - (block u 0 - e * block v 0) =
      37 * ((tr u r 0 - e * tr v r 0) - (tr u 0 0 - e * tr v 0 0)) := by
    unfold block
    simp only [mul_sum, ← sum_sub_distrib]
    calc
      _ = ∑ _ : J, ((tr u r 0 - e * tr v r 0) - (tr u 0 0 - e * tr v 0 0)) := by
        apply sum_congr rfl
        intro j _
        have f := h r j
        omega
      _ = _ := by simp [sum_const, ZMod.card, nsmul_eq_mul, mul_sub]
  rw [a.center,b.center] at g
  have x := a.limit r
  have y := b.limit r
  rcases sgn with rfl|rfl <;> omega

theorem joint {u v : Grid} (a : Bounds u) (b : Bounds v)
    (odd : ∀ r j, 2 ∣ u r j - v r j) (p : high u v)
    {e : ℤ} (sgn : e=1 ∨ e= -1) (h : low u v e) :
    e=1 ∧ ∀ r j, u r j - v r j = u 0 j - v 0 j := by
  have t : 3 ∣ block u 1 - block v 1 := by
    unfold block
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro j _
    rw [times_three a b odd p]
    exact dvd_mul_right _ _
  have he : e=1 := by
    have d := (totals a b sgn h 1).1
    have f := a.unit
    rcases sgn with g|g
    · exact g
    rw [g] at d
    omega
  refine ⟨he, ?_⟩
  intro r j
  have c := (totals a b sgn h r).2
  have q := h r j
  have r₀ := times_three a b odd p 0 j
  have r₁ := times_three a b odd p r j
  rw [he] at c q
  omega

theorem recover {u v : Grid} (same : ∀ r j, u r j - v r j = u 0 j - v 0 j)
    (last : (∀ j, col u j = col v j) ∨ (∀ j, col u j = -col v j))
    (witness : ∃ j, col u j = col v j ∧ col u j ≠ 0) : u=v := by
  have s (j : J) : col u j = col v j := by
    rcases last with h|h
    · exact h j
    obtain ⟨k,hk,ne⟩ := witness
    have m := h k
    omega
  funext r j
  have t : col u j - col v j = 9 * (u 0 j - v 0 j) := by
    unfold col
    rw [← sum_sub_distrib]
    calc
      _ = ∑ _ : R, (u 0 j - v 0 j) := sum_congr rfl fun k _ => same k j
      _ = _ := by simp [sum_const, ZMod.card, nsmul_eq_mul, mul_sub]
  have y := s j
  have z := same r j
  omega

theorem column_change {u v : Grid}
    (hu : ∀ r j, j ≠ 0 → u r j = 1 ∨ u r j = -1)
    (hv : ∀ r j, j ≠ 0 → v r j = 1 ∨ v r j = -1)
    (same : ∀ r j, u r j - v r j = u 0 j - v 0 j)
    (j : J) (hj : j ≠ 0) (diff : col u j ≠ col v j) :
    col u j = 9 ∨ col u j = -9 := by
  have d : u 0 j ≠ v 0 j := by
    intro eq
    apply diff
    unfold col
    apply sum_congr rfl
    intro r _
    have x := same r j
    omega
  have all (r : R) : u r j = u 0 j := by
    have h := same r j
    have a := hu r j hj
    have b := hv r j hj
    have c := hu 0 j hj
    have e := hv 0 j hj
    omega
  have eq : col u j = 9 * u 0 j := by
    unfold col
    rw [sum_congr rfl (fun r _ => all r)]
    simp [sum_const, ZMod.card, nsmul_eq_mul]
  have w := hu 0 j hj
  omega

theorem determined {u v : Grid} (a : Bounds u) (b : Bounds v)
    (odd : ∀ r j, 2 ∣ u r j - v r j)
    (hu : ∀ r j, j ≠ 0 → u r j = 1 ∨ u r j = -1)
    (hv : ∀ r j, j ≠ 0 → v r j = 1 ∨ v r j = -1)
    (nz : ∀ j, j ≠ 0 → col u j ≠ 0) (size : ∑ j, col u j ^ 2 ≤ 650)
    (p : high u v) {e : ℤ} (sgn : e=1 ∨ e= -1) (h : low u v e)
    (last : (∀ j, col u j = col v j) ∨ (∀ j, col u j = -col v j)) : u=v := by
  have same := (joint a b odd p sgn h).2
  apply recover same last
  by_contra miss
  have bound (j : J) : (if j = 0 then 0 else (81:ℤ)) ≤ col u j ^ 2 := by
    split
    · exact sq_nonneg _
    next hj =>
      have d : col u j ≠ col v j := fun eq => miss ⟨j,eq,nz j hj⟩
      rcases column_change hu hv same j hj d with q|q <;> rw [q] <;> norm_num
  have lower := (sum_le_sum (fun j (_ : j ∈ (univ : Finset J)) => bound j)).trans size
  have eq (j : J) : (if j = 0 then 0 else (81:ℤ)) = 81 - (if j = 0 then 81 else 0) := by
    split <;> norm_num
  simp [eq, sum_sub_distrib, sum_const, ZMod.card, nsmul_eq_mul] at lower

end Legendre.SkewSpectrum
