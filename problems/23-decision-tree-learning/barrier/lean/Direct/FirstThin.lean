import Direct.FirstProduct

/-! An all-width bound on the change of a decreasing event under thinning. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

namespace Product
variable {V : Type} {j : ℕ} {p : ℚ}

def bit (P : Prop) : ℚ := if P then 1 else 0

theorem bitmono {A B : Prop} (h : A → B) : bit A ≤ bit B := by
  by_cases a : A
  · simp [bit,a,h a]
  · simp only [bit,if_neg a]
    split <;> simp

theorem bitpos (A : Prop) : 0 ≤ bit A := by unfold bit; split <;> simp

theorem bitand (A B : Prop) : bit (A ∧ B) = bit A * bit B := by
  by_cases a : A <;> simp [bit,a]

def chance (p : ℚ) (S : Finset V) (E : Finset V → Prop) :=
  avg p S (fun t => bit (E t))

def Down (E : Finset V → Prop) := ∀ ⦃A B⦄, A ⊆ B → E B → E A

theorem chance_pos (lo : 0 ≤ p) (hi : p ≤ 1)
    (S : Finset V) (E : Finset V → Prop) : 0 ≤ chance p S E :=
  nonneg lo hi S (fun _ => bitpos _)

theorem chance_mono (lo : 0 ≤ p) (hi : p ≤ 1)
    (S : Finset V) {E F : Finset V → Prop} (h : ∀ A, E A → F A) :
    chance p S E ≤ chance p S F := mono lo hi S (fun A => bitmono (h A))

theorem associate (lo : 0 ≤ p) (hi : p ≤ 1)
    (S : Finset V) {I : Type} (J : Finset I) (E : I → Finset V → Prop)
    (down : ∀ i, Down (E i)) :
    (∏ i ∈ J, chance p S (E i)) ≤ chance p S (fun A => ∀ i ∈ J, E i A) := by
  induction J using Finset.induction_on with
  | empty => simp [chance,bit]
  | @insert i J h ih =>
    let F := fun A => ∀ k ∈ J, E k A
    have step := harris lo hi S (fun A => bit (E i A)) (fun A => bit (F A))
      (fun _ _ st => bitmono (down i st)) (fun _ _ st =>
        bitmono (fun v k hk => down k st (v k hk)))
    rw [prod_insert h]
    apply le_trans (mul_le_mul_of_nonneg_left ih (chance_pos lo hi S (E i)))
    simpa only [chance, F, forall_mem_insert, bitand] using step

/-- The term with all a's in a product has weight (1-p)^j.
Every other term is at least b^j. -/
theorem scalar (lo : 0 ≤ p) (hi : p ≤ 1) {a b : ℚ}
    (hb : 0 ≤ b) (le : b ≤ a) (j : ℕ) :
    (1-p)^j*(a^j-b^j) ≤ ((1-p)*a+p*b)^j-b^j := by
  let c := (1-p)*a+p*b
  have p0 := sub_nonneg.mpr hi
  have p1 : 1-p ≤ 1 := by linarith
  have a0 := hb.trans le
  have ca : (1-p)*a ≤ c := le_add_of_nonneg_right (mul_nonneg lo hb)
  induction j with
  | zero => simp
  | succ j ih =>
    have g := mul_le_mul (show (1-p)^j*(a^j-b^j) ≤ c^j-b^j from ih) ca
      (mul_nonneg p0 a0) (le_trans (mul_nonneg (pow_nonneg p0 _)
        (sub_nonneg.mpr (pow_le_pow_left₀ hb le j))) ih)
    have z : (1-p)^j ≤ 1 := pow_le_one₀ p0 p1
    have r := mul_le_mul_of_nonneg_right z
      (mul_nonneg (mul_nonneg (pow_nonneg hb j) p0) (sub_nonneg.mpr le))
    dsimp [c] at g
    simp only [pow_succ]
    linarith only [g,r]

theorem half (lo : 0 ≤ p) (hi : p ≤ 1) (mass : 1/2 ≤ (1-p)^j)
    {a b : ℚ} (hb : 0 ≤ b) (le : b ≤ a) :
    (1-1/2) * a^j + (1/2)*b^j ≤ ((1-p)*a+p*b)^j := by
  have k := mul_le_mul_of_nonneg_right mass (sub_nonneg.mpr (pow_le_pow_left₀ hb le j))
  linarith only [k,scalar lo hi hb le j]

/-- Thinning a decreasing event, with rational bias and integral powers. -/
theorem thin (lo : 0 ≤ p) (hi : p ≤ 1) (mass : 1/2 ≤ (1-p)^j)
    (S : Finset V) {E : Finset V → Prop} (down : Down E) :
    chance (1/2) S E ≤ (chance p S E)^j := by
  induction S using Finset.induction_on generalizing E with
  | empty =>
    by_cases e : E ∅
    · simp [chance,bit,e]
    · simp only [chance,empty,bit,if_neg e]
      exact pow_nonneg (le_refl _) _
  | @insert i T fresh ih =>
    let F := fun A : Finset V => E (insert i A)
    have sm : Down F := fun _ _ s => down (insert_subset_insert i s)
    have less : chance p T F ≤ chance p T E :=
      chance_mono lo hi T (fun A => down (subset_insert i A))
    unfold chance
    rw [split_bit _ fresh,split_bit _ fresh]
    apply le_trans _ (half lo hi mass (chance_pos lo hi T F) less)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih down) (by norm_num))
      (mul_le_mul_of_nonneg_left (ih sm) (by norm_num))

end Product

end Direct.First
