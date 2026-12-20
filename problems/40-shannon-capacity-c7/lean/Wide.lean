import Across

/-!
More pools raise the two bounds on choices to 64 and 16384. The sum of
the spare counts is less than half of S, so the earlier endpoint theorem
applies with its spare exponent enlarged to S.
-/
namespace C7.Wide
open Seven Seven.Template C7.Across
variable {Ω A N C R L I O : Type}
set_option maxHeartbeats 4000000

def cost (S E K P : Nat) : Nat :=
  (S+1)^P * 64^E * (16*10^40)^K * 16384^S * 4^(2100*(2*E+K+4*S))

theorem limits {S E K : Nat}
    (first : 10^40*E ≤ 10^24*S)
    (reserve : 10^40*K ≤ (8192*63*10^24)*S) : E ≤ S ∧ 2*K ≤ S := by
  omega

theorem combined {S E K : Nat} (ends : E ≤ S) (spares : 2*K ≤ S) :
    64^E * (16*10^40)^K * 16384^S ≤ 19^E * (16*10^40)^S * 333^S := by
  have h : (64*16384)^S ≤ (16*10^40)^(S-K) := by
    calc
      _ ≤ (64*16384)^(2*(S-K)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ = ((64*16384)^2)^(S-K) := Nat.pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  calc
    _ = (64^E * 16384^S) * (16*10^40)^K := by ac_rfl
    _ ≤ (64^S * 16384^S) * (16*10^40)^K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ends))
    _ = (64*16384)^S * (16*10^40)^K := by rw [Nat.mul_pow 64 16384]
    _ ≤ (16*10^40)^(S-K) * (16*10^40)^K := Nat.mul_le_mul_right _ h
    _ = (16*10^40)^S := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : K ≤ S)]
    _ ≤ 19^E * (16*10^40)^S :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem absorb {S E K P : Nat} (ends : E ≤ S) (spares : 2*K ≤ S) :
    cost S E K P ≤ Budget.loss S E S P := by
  unfold cost Budget.loss
  apply Nat.mul_le_mul
  · rw [Nat.mul_assoc ((S+1)^P) (64^E), Nat.mul_assoc ((S+1)^P),
        Nat.mul_assoc ((S+1)^P) (19^E), Nat.mul_assoc ((S+1)^P)]
    exact Nat.mul_le_mul_left _ (combined ends spares)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem from_average {d S E K P c m : Nat}
    (plans : List Ω) (w : Ω → Nat)
    (tree : Ω → Delay.Tree A N C R L I O)
    (members : Ω → List A) (encode : Ω → A → Row)
    (unique : ∀ i ∈ plans, (members i).Nodup)
    (size : ∀ i ∈ plans, ∀ x ∈ members i, (encode i x).length = d)
    (scheduled : ∀ i ∈ plans, (tree i).Schedule)
    (localRules : ∀ i ∈ plans, (tree i).Local (fun x y => apart (encode i x) (encode i y)))
    (fixed : ∀ i ∈ plans, ∀ x y,
        (tree i).input x (tree i).root = (tree i).input y (tree i).root)
    (complete : ∀ i ∈ plans, ∀ x y,
        (tree i).output x (tree i).root = (tree i).output y (tree i).root → x = y)
    (pos : 0 < S) (period : 10^40 ≤ m) (length : 5*d ≤ 10^28*S)
    (rate : Marked.base ≤ c) (small : c ≤ 4*Marked.base)
    (poly : (S+1)^P ≤ 2^S) (ends : E ≤ S) (spares : 2*K ≤ S)
    (total : 0 < (plans.map w).sum)
    (bound : (10^12+1)^((10^24-1)*S) * ((c^5)^d * (plans.map w).sum) ≤
      cost S E K P * (10^12)^((10^24-1)*S) *
        weighted plans w (fun i => score (c^5) (Marked.base^5) ((members i).map (encode i)))) :
    Code (Marked.smallest c (5*(m*d))) (5*(m*d)) := by
  apply Across.from_average plans w tree members encode unique size scheduled localRules
    fixed complete pos period length rate small poly ends (Nat.le_refl S) total
  exact Nat.le_trans bound
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (absorb ends spares)))

#print axioms C7.Wide.limits
#print axioms C7.Wide.absorb
#print axioms C7.Wide.from_average
end C7.Wide
