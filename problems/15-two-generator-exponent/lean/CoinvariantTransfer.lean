import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace CoinvariantTransfer

variable {A : Type*} [AddCommGroup A]

/-- Summing the translates kills the difference v−τ(v). The order
condition is only needed on v, so any period n of v suffices. -/
theorem sum_translates (τ : AddMonoid.End A) (n : ℕ) (d j v : A)
    (fixed : τ d = d) (period : (τ^n) v = v) (decomp : d = j + (v - τ v)) :
    n • d = ∑ i ∈ Finset.range n, (τ^i) j := by
  have term (i : ℕ) : d = (τ^i) j + ((τ^i) v - (τ^(i+1)) v) := calc
    d = (τ^i) d := by
      simpa only [AddMonoid.End.coe_pow] using (Function.iterate_fixed fixed i).symm
    _ = (τ^i) (j + (v - τ v)) := congrArg (τ^i) decomp
    _ = _ := by rw [map_add, map_sub, pow_succ]; rfl
  calc
    n • d = ∑ _i ∈ Finset.range n, d := by simp
    _ = _ := Finset.sum_congr rfl (fun i _ => term i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun i => (τ^i) v), period]
      simp

theorem nsmul_mem (τ : AddMonoid.End A) (J : AddSubgroup A)
    (stable : ∀ j ∈ J, τ j ∈ J) (n : ℕ) (d j v : A) (hj : j ∈ J)
    (fixed : τ d = d) (period : (τ^n) v = v) (decomp : d = j + (v - τ v)) :
    n • d ∈ J := by
  rw [sum_translates τ n d j v fixed period decomp]
  have powers (i : ℕ) : (τ^i) j ∈ J := by
    induction i with
    | zero => simpa using hj
    | succ i ih =>
      rw [pow_succ']
      exact stable _ ih
  exact J.sum_mem (fun i _ => powers i)

/-- The difference map whose image defines the coinvariant quotient. -/
def difference (τ : A →+ A) : A →+ A := AddMonoidHom.id A - τ

/-- Membership of a fixed target is unchanged on passing to the actual
coinvariant quotient, for order-five symmetries on groups killed by four. -/
theorem five_coinvariant_iff (τ : AddMonoid.End A) (period : τ^5 = 1)
    (J : AddSubgroup A) (stable : ∀ j ∈ J, τ j ∈ J)
    (four : ∀ a : A, (4 : ℕ) • a = 0) (d : A) (fixed : τ d = d) :
    (QuotientAddGroup.mk' (difference τ).range) d ∈
      J.map (QuotientAddGroup.mk' (difference τ).range) ↔ d ∈ J := by
  constructor
  · rintro ⟨j,hj,heq⟩
    have hdiff : d - j ∈ (difference τ).range :=
      QuotientAddGroup.eq_iff_sub_mem.mp heq.symm
    obtain ⟨v,hv⟩ := AddMonoidHom.mem_range.mp hdiff
    change v - τ v = d - j at hv
    have decomp : d = j + (v - τ v) := by rw [hv, add_sub_cancel]
    have hd := nsmul_mem τ J stable 5 d j v hj fixed (by rw [period]; rfl) decomp
    simpa only [show (5 : ℕ) = 4 + 1 by decide, add_nsmul, four, one_nsmul, zero_add] using hd
  · intro hd
    exact ⟨d, hd, rfl⟩

/-- Arithmetic of the orbit count after inserting the group order and
its 80 fixed indices. The fixed-index count is established separately. -/
theorem coordinate_count :
    (15360 * (15360 + 1) / 2 + 4 * (80 * (80 + 1) / 2)) / 5 = 23597088 := by decide

#print axioms sum_translates
#print axioms nsmul_mem
#print axioms five_coinvariant_iff
end CoinvariantTransfer
