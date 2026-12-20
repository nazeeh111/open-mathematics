import Direct.StableParity

/-! Force the early queries into the set of variables of the approximating parity. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes Direct.Primes.Depth
open scoped Classical
noncomputable section
namespace Direct.Stability
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I] {f p : Fn I}
  {P A : Finset I} {d b : ℕ} {i : I}

omit [Fintype I] in
theorem pin_rule (par : parityOn P p) (i : I) (v : Bool) :
    parityOn (P.erase i) (step p i v) := by
  intro x j
  by_cases eq : j = i
  · subst j
    have e : fixBits {i} (fun _ => v) (turn i x) = fixBits {i} (fun _ => v) x := by
      funext k
      by_cases h : k = i <;> simp [turn,fixBits,h]
    simp [step,pin,e]
  have c : fixBits {i} (fun _ => v) (turn j x) =
      turn j (fixBits {i} (fun _ => v) x) := by
    funext k
    by_cases h : k = j
    · subst k
      simp [turn,fixBits,eq]
    simp [turn,fixBits,h]
  unfold step pin
  rw [c,par]
  simp only [mem_erase,Ne,eq,not_false_eq_true,true_and]

theorem blind (real : Realized d f) (par : parityOn P p) (many : d < P.card) :
    2*ham f p = Fintype.card (Input I) := by
  induction d generalizing f p P with
  | zero =>
    obtain ⟨T,h,rfl⟩ := real
    cases T with
    | ask => rw [height] at h; omega
    | leaf v =>
      obtain ⟨i,mem⟩ := card_pos.mp many
      let W := fun x => if v = p x then 0 else 1
      have eq : ∑ x, W (turn i x) = ∑ x, W x := Equiv.sum_comp (flipE i) W
      have decomp : 2*(∑ x, W x) = (∑ x, W x) + ∑ x, W (turn i x) := by rw [eq,two_mul]
      change 2*(∑ x, W x) = _
      rw [decomp,← sum_add_distrib]
      have ee : (∑ _x : Input I, (1 : ℕ)) = Fintype.card (Input I) := by simp
      refine Eq.trans (sum_congr rfl ?_) ee
      intro x _
      simp only [W,par x i,mem,if_true]
      cases v <;> cases p x <;> rfl
  | succ d ih =>
    have fit : d+1 ≤ (univ : Finset I).card := many.le.trans (card_le_card (subset_univ P))
    have u : Uses univ f := by
      intro x y h
      have e : x = y := funext fun j => h j (mem_univ _)
      rw [e]
    obtain ⟨i,_,each⟩ := pick fit u real
    have n : d < (P.erase i).card := by
      by_cases e : i ∈ P
      · rw [card_erase_of_mem e]; omega
      rw [erase_eq_of_not_mem e]
      omega
    have l := ih (each false) (pin_rule par i false) n
    have r := ih (each true) (pin_rule par i true) n
    rw [← split_mass _ _ i]
    omega

theorem first (lower : ∀ v, Realized d (step f i v)) (par : parityOn P p)
    (size : P.card = d+1) (near : 2*ham f p < Fintype.card (Input I)) :
    i ∈ P := by
  by_contra away
  have many : d < (P.erase i).card := by rw [erase_eq_of_not_mem away,size];omega
  have l := blind (lower false) (pin_rule par i false) many
  have r := blind (lower true) (pin_rule par i true) many
  rw [← split_mass _ _ i] at near
  omega

/-- The first b levels have to be chosen from P. When the budget b
reaches zero the remaining depth is unrestricted apart from d. -/
def fromSet (P : Finset I) : ℕ → ℕ → Fn I → Prop
  | _, 0, f => Realized 0 f
  | 0, d+1, f => Realized (d+1) f
  | b+1, d+1, f => ∃ i ∈ P, ∀ v, fromSet (P.erase i) b d (step f i v)

theorem force_prefix (real : Realized d f) (par : parityOn P p) (size : P.card = d)
    (cap : b ≤ d) (near : 2^b*ham f p < Fintype.card (Input I)) :
    fromSet P b d f := by
  induction b generalizing d f p P with
  | zero => cases d <;> exact real
  | succ b ih =>
    cases d with
    | zero => omega
    | succ d =>
      have fit : d+1 ≤ (univ : Finset I).card := by rw [← size]; exact card_le_card (subset_univ P)
      have u : Uses univ f := by
        intro x y h
        have e : x = y := funext fun j => h j (mem_univ _)
        rw [e]
      obtain ⟨i,_,each⟩ := pick fit u real
      rw [pow_succ,mul_assoc] at near
      have twice : 2*ham f p < Fintype.card (Input I) :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) b)) near
      have mem := first each par size twice
      rw [fromSet]
      refine ⟨i,mem,?_⟩
      intro v
      refine ih (each v) (pin_rule par i v)
        (by rw [card_erase_of_mem mem,size];omega) (by omega) ?_
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) near
      rw [← split_mass _ _ i]
      cases v <;> omega

end Direct.Stability
