import Compression
import Equality

/-!
# A two-ratio obstruction for leave-one-out Williams squares

For p = n+1 and 0 ≤ b ≤ (p−1)/2 the function `compressed` is twice
the physical column plus one. We state the obstruction with only three
prescribed rows and an arbitrary symbol indexing. In particular the other
rows need not come from multiplication. The choice between the two
orientations of the fold is absorbed by the symbol indexing.
-/

namespace Balance.Fold
open Finset
variable {n : ℕ}

/-- The entries of two rows on the nonzero residues x and a*x. -/
def Paired (P : Layout n) (r t : Fin n) (b : ℕ) (a : ℤ)
    (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n,
    2*((P.pos r (e i)).val : ℤ)+1 = compressed b i.succ ∧
    2*((P.pos t (e i)).val : ℤ)+1 = compressed b (stretch a i.succ)

theorem paired_sum (P : Layout n) {r t : Fin n} {b : ℕ} {a : ℤ}
    {e : Equiv.Perm (Fin n)} (h : Paired P r t b a e) :
    reducedSum (n+1) b a = 2*P.D r t := by
  have he : stretch (p := n+1) a 0 = 0 := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [stretch, residue_val]
    simp
  unfold reducedSum Layout.D
  rw [Fin.sum_univ_succ, he, sub_self, abs_zero, zero_add,
      ← Equiv.sum_comp e (fun j => |((P.pos r j).val : ℤ) - (P.pos t j).val|), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hr, ht⟩ := h i
  rw [← hr, ← ht, abs_eq_max_neg, abs_eq_max_neg]
  omega

/-- The two tested distances cannot both be in the window. -/
lemma impossible {p b u v : ℤ} (hp : 17 ≤ p) (hm : p % 6 = 5)
    (hb : 0 ≤ b) (hb' : 2*b < p)
    (hu : 3*u = p^2-1-6*(b-b/2))
    (hv : v = p-1+2*b*(p-2-b))
    (hu' : 3*u = (p-1)*p-2 ∨ 3*u = (p-1)*p+4)
    (hv' : 3*v = (p-1)*p-2 ∨ 3*v = (p-1)*p+4) : False := by
  let k : ℤ := (p+1)/6
  have hk : p = 6*k-1 := by unfold k; omega
  have low : 2*k-3 ≤ b := by
    have h : 6*(b-b/2) = p+1 ∨ 6*(b-b/2) = p-5 := by
      rcases hu' with h|h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    omega
  have excess : 3*v ≤ (p-1)*p+4 := by omega
  by_cases small : k = 3
  · have h17 : p = 17 := by omega
    rw [h17] at hv hv' excess
    by_cases h : b = 3
    · rw [h] at hv
      norm_num at hv hv'
      omega
    · have hx : 0 ≤ (b-4)*(11-b) := mul_nonneg (by omega) (by omega)
      nlinarith
  · have hh : 0 ≤ (b-(2*k-3))*(p-2-b-(2*k-3)) :=
      mul_nonneg (by omega) (by omega)
    have ht : 0 ≤ (k-4)*(k+1) := mul_nonneg (by omega) (by omega)
    rw [hk] at hh excess hv
    nlinarith

/-- Applies in particular to the rows with slopes 1, 2 and -1.
The obstruction only uses the three stated rows. -/
theorem no_williams (P : Layout n) (hm : n % 6 = 4) (hn : 16 ≤ n)
    (b : ℕ) (hb : 2*b ≤ n) (r s t : Fin n) (hrs : r ≠ s) (hrt : r ≠ t)
    (e : Equiv.Perm (Fin n)) (h₂ : Paired P r s b 2 e) (hneg : Paired P r t b (-1) e) :
    P.imbalance ≠ 4*(n : ℚ)*(n-1)/9 := by
  intro he
  have hmod : n % 3 = 1 := by omega
  have hw := (P.equality hmod).mp he
  have hlow := (low_arith hmod).1
  have hp : (n+1)%6=5 := by omega
  have hd := reduced_two hp b (by omega)
  have hi := reduced_minus (slope_two hp) b (by omega)
  rw [paired_sum P h₂] at hd
  rw [paired_sum P hneg] at hi
  push_cast at hd hi
  refine impossible (p := (n:ℤ)+1) (b := b) (u := P.D r s) (v := P.D r t)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · linarith
  · linarith
  · rcases hw r s hrs with h|h
    · left; linarith
    · right; linarith
  · rcases hw r t hrt with h|h
    · left; linarith
    · right; linarith

end Balance.Fold
