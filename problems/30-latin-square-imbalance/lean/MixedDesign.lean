import MixedProfiles
import MixedPenalty

/-! Quantitative separation from a table of shifted and compressed
Williams columns. The comparison table need not be Latin. Each column
can use its own parametrization, including inversion and reversal. -/

namespace Balance.Mixed
open Finset Fold
variable {n : ℕ}

/-- In the nonzero residue coordinates f, the row permutation e
acts by multiplication by a. -/
def Tracks (f e : Equiv.Perm (Fin n)) (a : ℤ) : Prop :=
  ∀ i, (f (e i)).succ = stretch a (f i).succ

def EitherWay (f e : Equiv.Perm (Fin n)) (a : ℤ) : Prop :=
  Tracks f e a ∨ Tracks f e.symm a

/-- Only absolute differences within a column are specified, so
reversing any column is allowed. The two actions can be read in
either direction, also when a column uses inverse row labels. -/
def Model (Q : Fin n → Fin n → ℤ) (u v : Equiv.Perm (Fin n)) : Prop :=
  ∀ s, ∃ (b : ℕ) (f : Equiv.Perm (Fin n)), 2*b ≤ n ∧
    EitherWay f u 3 ∧ EitherWay f v (-2) ∧
    ∀ i j, 2 * |Q i s - Q j s| =
      |compressed b (f i).succ - compressed b (f j).succ|

private lemma long_of_action {f e : Equiv.Perm (Fin n)} {a : ℤ} (h : Tracks f e a)
    (hi : InvertibleSlope (n+1) (a*a-1)) : Long e := by
  let p : ℤ := ↑(n+1 : ℕ)
  let x (i : Fin n) : ℤ := (f i).succ.val
  have step (i : Fin n) : x (e i) ≡ a*x i [ZMOD p] := by
    unfold x
    rw [h i]
    exact residue_congr (n+1) _
  have twice (i : Fin n) : e (e i) ≠ i := by
    intro bad
    obtain ⟨l,hl⟩ := hi
    have hx := (step (e i)).trans ((step i).mul_left a)
    rw [bad] at hx
    have hz := ((hx.symm.sub (Int.ModEq.refl (x i))).mul_left l)
    rw [sub_self, mul_zero, ← mul_assoc,
      show a*a*x i - x i = (a*a-1)*x i by ring, ← mul_assoc] at hz
    have z := (hl.mul_right (x i)).symm.trans hz
    change (1*x i) % p = 0 % p at z
    have lo : 0 < x i := by unfold x; simp
    have hi' : x i < p := by unfold x p; exact_mod_cast (f i).succ.isLt
    rw [one_mul, Int.emod_eq_of_lt lo.le hi', Int.zero_emod] at z
    omega
  exact fun i => ⟨fun eq => twice i (by rw [eq,eq]), twice i⟩

private lemma long_either {f e : Equiv.Perm (Fin n)} {a : ℤ}
    (h : EitherWay f e a) (hi : InvertibleSlope (n+1) (a*a-1)) : Long e := by
  rcases h with h|h
  · exact long_of_action h hi
  have hl := long_of_action h hi
  intro i
  constructor
  · intro e1
    exact (hl (e i)).1 (by rw [Equiv.symm_apply_apply]; exact e1.symm)
  · intro e2
    apply (hl (e (e i))).2
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact e2.symm

private lemma column {f e : Equiv.Perm (Fin n)} {a : ℤ} {b : ℕ} (y : Fin n → ℤ)
    (h : Tracks f e a)
    (hy : ∀ i j, 2 * |y i - y j| =
      |compressed b (f i).succ - compressed b (f j).succ|) :
    reducedSum (n+1) b a = 2 * ∑ i, |y i - y (e i)| := by
  have he : stretch (p := n+1) a 0 = 0 := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [stretch, residue_val]
    simp
  unfold reducedSum
  rw [Fin.sum_univ_succ, he, sub_self, abs_zero, zero_add,
      ← Equiv.sum_comp f (fun i => |compressed b i.succ - compressed b (stretch a i.succ)|),
      mul_sum]
  exact sum_congr rfl fun i _ => by rw [hy i (e i), h i]

lemma column_either {f e : Equiv.Perm (Fin n)} {a : ℤ} {b : ℕ} (y : Fin n → ℤ)
    (h : EitherWay f e a)
    (hy : ∀ i j, 2 * |y i - y j| =
      |compressed b (f i).succ - compressed b (f j).succ|) :
    reducedSum (n+1) b a = 2 * ∑ i, |y i - y (e i)| := by
  rcases h with h|h
  · exact column y h hy
  rw [column y h hy, ← Equiv.sum_comp e (fun i => |y i - y (e.symm i)|)]
  simp only [Equiv.symm_apply_apply]
  exact congrArg (fun z : ℤ => 2*z) (sum_congr rfl fun _ _ => abs_sub_comm _ _)

/-- The robust inequality on an arbitrary Latin square, with no search hypothesis. -/
theorem different_shifts (P : Layout n) (hm : n % 6 = 4)
    (Q : Fin n → Fin n → ℤ) {u v : Equiv.Perm (Fin n)} (h : Model Q u v) :
    9 * P.imbalance - 4*(n : ℚ)*(n-1) + 20 * edit (positions P) Q ≥
      2*(n : ℚ)*(n-28)/3 := by
  have hp : (n+1) % 6 = 5 := by omega
  obtain ⟨_, _, _, hu, hv, _⟩ := h ⟨0,by omega⟩
  have lu : Long u := long_either hu (by
    rw [show (3:ℤ)*3-1=2*4 by decide]
    exact product_slope (slope_two hp) (slope_four hp))
  have lv : Long v := long_either hv (by
    rw [show (-2:ℤ)* -2-1=3 by decide]
    exact slope_three hp)
  apply robust P (by omega) lu lv
  have per (s : Fin n) : ((n : ℤ)+1)^2-13 ≤
      3 * (3*(∑ i, |Q i s - Q (u i) s|) - 2*(∑ i, |Q i s - Q (v i) s|)) := by
    obtain ⟨b,f,hb,hu,hv,hy⟩ := h s
    have hh := mixed_margin hp b (by omega)
    rw [column_either (fun i => Q i s) hu hy,
        column_either (fun i => Q i s) hv hy, Nat.cast_add, Nat.cast_one] at hh
    linarith only [hh]
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => per i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, sum_sub_distrib,
    ← mul_sum, ← mul_sum, sum_comm (f := fun s i => |Q i s - Q (u i) s|),
    sum_comm (f := fun s i => |Q i s - Q (v i) s|)] at hs
  exact hs

end Balance.Mixed
