import Cyclic
import Frame

/-!
# Selected shifts of a permutation

Only the argument addition in Fin n is modular. In particular the
distance at an antipodal shift obeys a stronger congruence. We also
give an upper limit on the radius of a simultaneous prescription.
-/

namespace Balance.Selected
open Finset
variable {n : ℕ} [NeZero n]

def value (p : Equiv.Perm (Fin n)) (x : Fin n) : ℤ := (p x).val

def d (p : Equiv.Perm (Fin n)) (s : Fin n) : ℤ :=
  ∑ x, |value p x - value p (x+s)|

def table (p : Equiv.Perm (Fin n)) : Layout n where
  pos r := (Equiv.addRight r).trans p
  col u := ((Equiv.addLeft u).trans p).bijective

theorem translate (p : Equiv.Perm (Fin n)) (r s : Fin n) :
    (table p).D r (r+s) = d p s := by
  unfold d Layout.D
  rw [← Equiv.sum_comp (Equiv.addRight r)
    (fun x => |value p x - value p (x+s)|)]
  refine sum_congr rfl fun x _ => ?_
  change |value p (x+r) - value p (x+(r+s))| =
    |value p (x+r) - value p ((x+r)+s)|
  rw [add_assoc]

theorem realize (p : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (z : Fin n → ℤ)
    (h : ∀ s ∈ S, d p s = z s) :
    ∃ L : Fin n → Fin n → Fin n, ∃ hL : IsLatin L,
      ∀ r, ∀ s ∈ S, (layoutOf hL).D r (r+s) = z s := by
  refine ⟨(table p).square, (table p).latin, fun r s hs => ?_⟩
  simpa only [Layout.D, Layout.recover] using (translate p r s).trans (h s hs)

omit [NeZero n] in
lemma rank_total (p : Equiv.Perm (Fin n)) :
    2 * ∑ x, value p x = (n : ℤ)*(n-1) := by
  have tri (k : ℕ) : 2 * ∑ i ∈ range k, (i : ℤ) = (k : ℤ)*(k-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      push_cast
      linarith
  unfold value
  rw [Equiv.sum_comp p (fun x => (x.val : ℤ)),
      Fin.sum_univ_eq_sum_range (fun x => (x : ℤ)), tri]

theorem antipodal (p : Equiv.Perm (Fin n)) (s : Fin n) (hs : s ≠ 0)
    (h2 : s+s = 0) : ∃ k : ℤ, d p s = (n : ℤ)*(n-1) - 4*k := by
  let f (x : Fin n) := if value p x < value p (x+s) then value p x else 0
  have h (x : Fin n) : |value p x - value p (x+s)| =
      value p x + value p (x+s) - 2*(f x+f (x+s)) := by
    have ne : value p x ≠ value p (x+s) := by
      intro he
      unfold value at he
      have hp : p x = p (x+s) := Fin.ext (by exact_mod_cast he : (p x).val = (p (x+s)).val)
      exact hs (add_left_cancel ((p.injective hp).symm.trans (add_zero x).symm))
    unfold f
    rw [add_assoc, h2, add_zero, abs_eq_max_neg]
    split_ifs <;> omega
  have rot (g : Fin n → ℤ) : (∑ x, g (x+s)) = ∑ x, g x :=
    Equiv.sum_comp (Equiv.addRight s) g
  refine ⟨∑ x, f x, ?_⟩
  unfold d
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, rot]
  linarith [rank_total p]

theorem forced_upper {m : ℕ} (hn : n % 3 = 1) (he : n = 2*m)
    (p : Equiv.Perm (Fin n)) (s : Fin n) (hs : s ≠ 0) (h2 : s+s = 0)
    (hw : d p s = low n ∨ d p s = low n + 2) : d p s = low n + 2 := by
  obtain ⟨k,hk⟩ := antipodal p s hs h2
  have h := (low_arith hn).1
  have ha : 3*d p s - 3*low n =
      4*(2*(m : ℤ)^2-2*m-3*k)+2 := by
    rw [h,hk,he]
    push_cast
    ring
  omega

end Balance.Selected

namespace Balance.Frame
open Finset
variable {n : ℕ}

/-- The positive and negative entries of z specify two equally large
sets. Even a submatrix of the proposed form forces this inequality. -/
theorem radius (P : Layout n) (z : Vec n) (hz : ∑ i, z i = 0)
    (hs : ∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1) (base R : ℤ)
    (hd : ∀ i j, i ≠ j → z i ≠ 0 → z j ≠ 0 → P.D i j = base + R*z i*z j) :
    2 * R * normSq z * (normSq z-1) ≤ (2*base-n)*normSq z := by
  have e (i j : Fin n) :
      -(P.D i j) * z i * z j =
        (if i = j then (base+R)*z i^2 else 0)
        - base*z i*z j - R*z i^2*z j^2 := by
    by_cases h : i = j
    · subst j
      rcases hs i with hi|hi|hi <;> simp [hi]
    rw [if_neg h]
    by_cases hi : z i = 0
    · simp [hi]
    by_cases hj : z j = 0
    · simp [hj]
    rw [hd i j h hi hj]
    ring
  have pos : (n : ℤ)*normSq z ≤ 2*∑ s, form (coords P s) z z := by
    rw [mul_sum]
    simpa using sum_le_sum (s := (univ : Finset (Fin n)))
      (f := fun _ => normSq z) (g := fun s => 2*form (coords P s) z z)
        (fun s _ => coercive (P.col s) z hz)
  rw [all_forms] at pos
  simp_rw [e] at pos
  simp only [sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero, sum_ite_eq, mem_univ,
    if_true] at pos
  rw [← sum_mul, ← mul_sum] at pos
  unfold normSq at *
  linarith

end Balance.Frame
