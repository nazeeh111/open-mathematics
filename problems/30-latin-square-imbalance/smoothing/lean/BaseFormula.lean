import PrimeTable
import RankChange

/-!
The exact unedited profile. Fold.raw in the foundation uses 4*x-(2*b+1).
This is the orientation obtained from the paper by negating the symbol.
The argument of the rank in every row is multiplied by the same -1,
so the row distances agree. The overlap below excludes residue zero.
-/

namespace Balance.Smoothing
open Finset Fold Interval
noncomputable section

variable {n b : ℕ}

def overlap (n b : ℕ) (a : ℤ) : ℤ :=
  ∑ x : Fin n, inside b x.succ * inside b (stretch a x.succ)

lemma overlap_zero (n b : ℕ) (a : ℤ) :
    (∑ x : Fin (n+1), inside b x * inside b (stretch a x)) =
      1 + overlap n b a := by
  have h : stretch (p := n+1) a 0 = 0 := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [stretch, residue_val]
    simp
  rw [Fin.sum_univ_succ, h, overlap]
  simp [inside]

theorem ordinary (hp : (n+1).Prime) (hb : 2*b ≤ n)
    (hn : 2 ≤ n) (i c : Fin n)
    (ha : 0 < c.val) (he : c.val + 1 < n) :
    3 * (Prime.design hp hb).D i (multiply hp c i) =
       (n+1 : ℤ)^2 - 1 - 6 * ((b : ℤ) - overlap n b (c.val+1 : ℕ)) := by
  let a : ℤ := (c.val+1 : ℕ)
  have hc : InvertibleSlope (n+1) a :=
    Prime.unit_nat hp (by omega) (by omega)
  have hc' : InvertibleSlope (n+1) (1+a) := by
    rw [show 1+a = ((c.val+2 : ℕ) : ℤ) by unfold a; omega]
    exact Prime.unit_nat hp (by omega) (by omega)
  have hc'' : InvertibleSlope (n+1) (1-a) := by
    rw [show 1-a = -(c.val : ℤ) by unfold a; omega]
    exact slope_minus (Prime.unit_nat hp ha (by omega))
  have paired := paired_sum _ (Prime.specified hp hb i c a (Int.ModEq.refl _))
  rw [compression b (by omega) hc, overlap_zero] at paired
  have raw := raw_generic (b : ℤ) a (Prime.two_unit hp hn) hc hc' hc''
  rw [Nat.cast_add, Nat.cast_one] at raw
  change 3 * (Prime.design hp hb).D i (multiply hp c i) =
    (n+1 : ℤ)^2 - 1 - 6 * ((b : ℤ) - overlap n b a)
  linarith

theorem opposite (hp : (n+1).Prime) (hb : 2*b ≤ n) (hn : 2 ≤ n)
    (i c : Fin n) (he : c.val + 1 = n) :
    (Prime.design hp hb).D i (multiply hp c i) =
      (n : ℤ) + 2 * b * ((n : ℤ) - 1 - b) := by
  have neg : (-1:ℤ) ≡ (↑(c.val+1:ℕ) : ℤ) [ZMOD (↑(n+1:ℕ):ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨1, by omega⟩
  have h := paired_sum _ (Prime.specified hp hb i c (-1) neg)
  rw [reduced_minus (Prime.two_unit hp hn) b (by omega)] at h
  push_cast at h
  linarith

theorem edited_latin (hp : (n+1).Prime) (hb : 2*b ≤ n) (R : Runs n) :
    IsLatin (R.modified (Prime.design hp hb)).square :=
  R.latin _

end
end Balance.Smoothing
