import Direct.Counting

/-!
A dyadic budget for summing over all attempted window lengths.
A zero length omits the window. Every fee is a natural number.
-/

open Finset
open scoped Classical
noncomputable section

namespace Direct.Windows

def fee (q h : ℕ) := 2^(q - h/4)
def reserve (q h : ℕ) := (8 - h%4)*fee q h

theorem charge {q h : ℕ} (cap : h ≤ q) :
    fee q h + reserve q (h+1) ≤ reserve q h := by
  by_cases wrap : h%4 = 3
  · have step : fee q h = 2*fee q (h+1) := by
      unfold fee
      rw [show q - h/4 = (q-(h+1)/4) + 1 by omega,pow_succ,mul_comm]
    unfold reserve
    rw [wrap,show (h+1)%4 = 0 by omega,step]
    omega
  unfold reserve fee
  rw [show (h+1)/4 = h/4 by omega,show (h+1)%4 = h%4 + 1 by omega]
  have p : h%4 = 0 ∨ h%4 = 1 ∨ h%4 = 2 := by omega
  rcases p with a|a|a <;> rw [a] <;> omega

theorem balance (q n : ℕ) (cap : n ≤ q+1) :
    (∑ h ∈ range n, fee q h) + reserve q n ≤ 8*2^q := by
  induction n with
  | zero => simp [reserve,fee]
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    exact (Nat.add_le_add_left (charge (by omega : n ≤ q)) _).trans (ih (by omega))

theorem budget (q : ℕ) :
    (∑ h : Fin (q+1), fee q h.val) ≤ 8*2^q := by
  have eq : (univ : Finset (Fin (q+1))).image Fin.val = range (q+1) := by
    ext h
    simp only [mem_image,mem_univ,true_and,mem_range]
    exact ⟨by rintro ⟨i,rfl⟩; exact i.isLt, fun hi => ⟨⟨h,hi⟩,rfl⟩⟩
  have b := balance q (q+1) le_rfl
  rw [← eq, sum_image (fun _ _ _ _ h => Fin.ext h)] at b
  exact le_trans (Nat.le_add_right _ _) b

variable {J X : Type} [Fintype J] [Fintype X]

theorem fee_bound (q : ℕ) (h : J → Fin (q+1)) :
    (∏ i, fee q (h i).val) * 2^(∑ i, (h i).val/4) = 2^(q * Fintype.card J) := by
  rw [← prod_pow_eq_pow_sum,←prod_mul_distrib]
  have eq : (∏ _ : J, 2^q : ℕ) = 2^(q*Fintype.card J) := by
    rw [prod_const,card_univ,pow_mul]
  refine Eq.trans ?_ eq
  apply prod_congr rfl
  intro i _
  have hq := (h i).isLt
  unfold fee
  rw [← pow_add, Nat.sub_add_cancel (by omega)]

/-- Apply no independence assumption to the prescribed events.
All that is used is a bound for each length vector separately. -/
theorem price_union {q d : ℕ} (E : Finset X) (F : (J → Fin (q+1)) → Finset X)
    (cover : ∀ x ∈ E, ∃ h, x ∈ F h)
    (each : ∀ h, 2^(d + 3*Fintype.card J + ∑ i, (h i).val/4) * (F h).card ≤ Fintype.card X) :
    2^d * E.card ≤ Fintype.card X := by
  let total := 2^(q*Fintype.card J)
  let L := 2^(3*Fintype.card J)*total
  let bill := fun h : J → Fin (q+1) => ∏ i, fee q (h i).val
  have per : ∀ h, L*(2^d*(F h).card) ≤ bill h * Fintype.card X := by
    intro h
    have a := Nat.mul_le_mul_left (bill h) (each h)
    rw [pow_add,pow_add] at a
    refine le_trans (le_of_eq ?_) a
    dsimp only [L,total]
    rw [← fee_bound q h]
    dsimp only [bill]
    ac_rfl
  have fees : ∑ h, bill h ≤ L := by
    unfold bill
    rw [← Fintype.prod_sum (fun (_ : J) (h : Fin (q+1)) => fee q h.val),
      prod_const,card_univ]
    refine (Nat.pow_le_pow_left (budget q) _).trans_eq ?_
    rw [mul_pow,← pow_mul,show (8:ℕ) = 2^3 by rfl,← pow_mul]
  have sub : E ⊆ univ.biUnion F :=
    fun x hx => mem_biUnion.mpr ((cover x hx).imp (fun i hi => ⟨mem_univ _,hi⟩))
  have sum := sum_le_sum (s := univ) (fun h _ => per h)
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul] at sum
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L by unfold L total; positivity)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((card_le_card sub).trans card_biUnion_le))).trans
    (sum.trans (Nat.mul_le_mul_right _ fees))

end Direct.Windows
