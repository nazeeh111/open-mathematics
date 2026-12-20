import Response
import Insert

/-! A finite certificate relating the linear constraints on rank changes
to actual row distances of a Latin square. -/
namespace Balance.Independent
open Finset Selected Response
variable {n : ℕ} [NeZero n]

def coefficientSum (p : Equiv.Perm (Fin n)) (z : Fin n → ℤ) (s : Fin n) : ℤ :=
  -∑ i, (against (value p) z i (i+s) + against (value p) z i (i-s))

theorem response (p q : Equiv.Perm (Fin n)) (s : Fin n) (hs : s ≠ 0)
    (pres : ∀ i, value p i < value p (i+s) ↔ value q i < value q (i+s)) :
    d q s - d p s = 2 * coefficientSum p (value q - value p) s := by
  let z := value q - value p
  have hz : ∑ i, z i = 0 := by
    simp only [z, Pi.sub_apply, sum_sub_distrib]
    linarith [rank_total p, rank_total q]
  have hn (i : Fin n) : value p i ≠ value p (i+s) := by
    intro he
    unfold value at he
    have hi : p i = p (i+s) := Fin.ext (by exact_mod_cast he : (p i).val = (p (i+s)).val)
    exact hs (add_left_cancel ((p.injective hi).symm.trans (add_zero i).symm))
  have hm (i : Fin n) : value p i < value p (i+s) ↔
      value p i + z i < value p (i+s) + z (i+s) := by
    simp only [z, Pi.sub_apply, add_sub_cancel]
    exact pres i
  have h := Response.linear (Equiv.addRight s) (value p) z hn hm hz
  have he : value p + z = value q := by ext i; simp [z]
  rw [he] at h
  unfold coefficientSum
  rw [mul_neg, ← neg_mul]
  have symm (i : Fin n) : (Equiv.addRight s).symm i = i - s := by
    apply (Equiv.addRight s).injective
    rw [Equiv.apply_symm_apply]
    exact (sub_add_cancel i s).symm
  simp_rw [symm] at h
  exact h

theorem from_changes (p q : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (dstar : Fin n → ℤ)
    (nonzero : ∀ s ∈ S, s ≠ 0)
    (pres : ∀ s ∈ S, ∀ i, value p i < value p (i+s) ↔ value q i < value q (i+s))
    (target : ∀ s ∈ S, 2 * coefficientSum p (value q - value p) s = dstar s - d p s) :
    ∃ L : Fin n → Fin n → Fin n, ∃ hL : IsLatin L,
      ∀ r, ∀ s ∈ S, (layoutOf hL).D r (r+s) = dstar s := by
  apply realize q
  intro s hs
  have he := (response p q s (nonzero s hs) (pres s hs)).trans (target s hs)
  omega

end Balance.Independent
