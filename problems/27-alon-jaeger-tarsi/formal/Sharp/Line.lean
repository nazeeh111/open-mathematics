import Sharp.Hyperplanes

/-!
# Two independent lists in a small cover

Through a private point of a basis label, take a line parallel to
every other basis hyperplane. Its remaining points require distinct
labels outside the basis.
-/
namespace AJT.Seven
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]
    {X I : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype I]

lemma line [DecidableEq I] (L : I → X →ₗ[ZMod p] ZMod p) (bad : I → ZMod p)
    (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i)
    (S : Finset I) (sn : S.Nonempty)
    (du : ∀ j ∈ S, ∃ y, ∀ i ∈ S, L i y = (if i=j then 1 else 0)) :
    Fintype.card (↥S) + p ≤ Fintype.card I + 1 := by
  classical
  obtain ⟨j,hj⟩ := sn
  obtain ⟨x,hx,nx⟩ := priv j
  obtain ⟨y,hy⟩ := du j hj
  let D := {t : ZMod p // t ≠ 0}
  choose f hf using fun t : D => cover (x+t.val • y)
  have val (t : D) : L (f t) x + t.val * L (f t) y = bad (f t) := by
    simpa only [map_add,map_smul,smul_eq_mul] using hf t
  have miss (t : D) : f t ∉ S := by
    intro h
    have eq := val t
    rw [hy _ h] at eq
    split at eq
    next e =>
      rw [e,hx,mul_one] at eq
      exact t.property (add_eq_left.mp eq)
    next n =>
      rw [mul_zero,add_zero] at eq
      exact nx _ n eq
  have n (t : D) : L (f t) y ≠ 0 := by
    intro h
    have eq := val t
    rw [h,mul_zero,add_zero] at eq
    exact nx (f t) (fun e => miss t (e.symm ▸ hj)) eq
  have inj : Function.Injective f := by
    intro u v e
    have eq := val u
    rw [e] at eq
    exact Subtype.ext (mul_right_cancel₀ (n v) (add_left_cancel (eq.trans (val v).symm)))
  let g : ↥S ⊕ D → I := Sum.elim Subtype.val f
  have gi : Function.Injective g := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact False.elim (miss b ((show a.val = f b from e) ▸ a.property))
    · exact False.elim (miss a ((show f a = b.val from e).symm ▸ b.property))
    · exact congrArg Sum.inr (inj e)
  have le := Fintype.card_le_of_injective g gi
  have k := Fintype.card_congr (Equiv.optionSubtypeNe (0 : ZMod p))
  rw [Fintype.card_sum] at le
  rw [Fintype.card_option,ZMod.card] at k
  unfold D at le
  omega

omit [Fact p.Prime] in
lemma numeric {h m r : ℕ} (hp : 7 ≤ p) (odd : p = 2*h+1)
    (le : r + p ≤ m+1) (size : m ≤ r+r+2) (hi : p^r * h^(m-1) ≤ p^(m-1)) :
    False := by
  have pp : 0 < p := by omega
  have hs : p ≤ h^2 := by nlinarith [show 3 ≤ h by omega]
  have top : p^10 < (h^2)^9 := by
    have step : 3*p ≤ 7*h := by omega
    have low : 7^18 < 3^18*p^8 := lt_of_lt_of_le (by norm_num : (7:ℕ)^18 < 3^18*7^8)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
    have mid := Nat.pow_le_pow_left step 18
    rw [mul_pow,mul_pow] at mid
    rw [← pow_mul]
    refine Nat.lt_of_mul_lt_mul_left (a:=7^18) ?_
    apply lt_of_lt_of_le _ mid
    simpa only [mul_assoc,← pow_add] using Nat.mul_lt_mul_of_pos_right low (pow_pos pp 10)
  have strong (t : ℕ) : 9 ≤ t → p^(t+1) < (h^2)^t := by
    intro ht
    induction t, ht using Nat.le_induction with
    | base => exact top
    | succ t _ ih =>
      rw [pow_succ _ (t+1),pow_succ (h^2)]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih pp) (Nat.mul_le_mul_left _ hs)
  have sq := Nat.mul_le_mul hi hi
  rw [mul_mul_mul_comm,← pow_add,← pow_add,← pow_add,← two_mul (m-1),pow_mul] at sq
  have lo := Nat.pow_le_pow_right pp (show m-2 ≤ r+r by omega)
  have bd := (Nat.mul_le_mul_right _ lo).trans sq
  apply (not_lt.mpr bd)
  have k := Nat.mul_lt_mul_of_pos_left (strong (m-1) (by omega)) (pow_pos pp (m-2))
  rw [← pow_add,show m-2+(m-1+1) = 2*(m-1) by omega] at k
  exact k

end
end AJT.Seven
