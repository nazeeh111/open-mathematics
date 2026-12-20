import Direct.AnchorRetry

/-! All visited bits have the fair coin recursion, with early stopping permitted. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt

def toss : ℕ → ℕ → ℚ
  | 0,z => if 0 < z then 1 else 0
  | n+1,z => (toss n (z-1) + toss n z) / 2

theorem toss_zero (n : ℕ) : toss n 0 = 0 := by
  induction n with
  | zero => simp [toss]
  | succ n ih => simp [toss,ih]

theorem toss_pos (n z : ℕ) : 0 ≤ toss n z := by
  induction n generalizing z with
  | zero => rw [toss];split <;> norm_num
  | succ n ih => rw [toss];exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

variable {I : Type}

def scarce : ℕ → ℕ → DT I → Input I → Prop
  | 0,z,_,_ => 0 < z
  | _+1,_,.leaf _,_ => False
  | n+1,z,.ask i l r,y => if y i then scarce n z r y else scarce n (z-1) l y

variable [DecidableEq I]

def swap (i : I) (y : Input I) : Input I := fun j => if j = i then !(y j) else y j

theorem twice (i : I) (y : Input I) : swap i (swap i y) = y := by
  funext j
  by_cases h : j = i <;> simp [swap,h]

theorem ignores (n z : ℕ) (t : DT I) (i : I) (no : i ∉ footprint t) (y : Input I) :
    scarce n z t (swap i y) ↔ scarce n z t y := by
  induction n generalizing t z with
  | zero => simp [scarce]
  | succ n ih =>
    cases t with
    | leaf b => simp [scarce]
    | ask j l r =>
      simp only [footprint,mem_insert,mem_union,not_or] at no
      have eq : swap i y j = y j := by simp [swap,Ne.symm no.1]
      simp only [scarce,eq,ih z r no.2.2,ih (z-1) l no.2.1]

variable [Fintype I]

def cnt (p : Input I → Prop) : ℚ := ∑ x, if p x then (1:ℚ) else 0

theorem mean_two (i : I) (p q : Input I → Prop)
    (hp : ∀ y, p (swap i y) ↔ p y) (hq : ∀ y, q (swap i y) ↔ q y) :
    cnt (fun y => if y i then q y else p y) = (cnt p + cnt q)/2 := by
  let A := fun y : Input I => if (if y i then q y else p y) then (1:ℚ) else 0
  let e : Input I ≃ Input I := ⟨swap i,swap i,twice i,twice i⟩
  have perm : ∑ y, A (swap i y) = ∑ y, A y :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have eq : ∑ y, A y + ∑ y, A (swap i y) = cnt p + cnt q := by
    unfold cnt
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro y _
    have f : swap i y i = !(y i) := by simp [swap]
    cases h : y i <;> simp [A,h,f,hp y,hq y,add_comm]
  rw [perm] at eq
  have aux : cnt (fun y : Input I => if y i then q y else p y) = ∑ y, A y := by
    apply sum_congr rfl
    intro y _
    cases h : y i <;> simp [A,h]
  rw [aux]
  rw [← eq]
  ring

theorem scarce_bound {t : DT I} (fr : fresh t) (n z : ℕ) :
    cnt (scarce n z t) ≤ trials I * toss n z := by
  induction n generalizing t z with
  | zero =>
    cases z <;> simp [cnt,scarce,toss,trials]
  | succ n ih =>
    cases t with
    | leaf b =>
      have nn := mul_nonneg (Nat.cast_nonneg (α := ℚ) (trials I)) (toss_pos (n+1) z)
      simpa [cnt,scarce] using nn
    | ask i l r =>
      rw [fresh] at fr
      have e : scarce (n+1) z (.ask i l r) =
          fun y => if y i then scarce n z r y else scarce n (z-1) l y :=
        by funext y;rw [scarce]
      rw [e,mean_two i _ _ (ignores n (z-1) l i fr.1)
        (ignores n z r i fr.2.1),toss,← mul_div_assoc,mul_add]
      exact div_le_div_of_nonneg_right (add_le_add (ih fr.2.2.1 _) (ih fr.2.2.2 _)) (by norm_num)

end Hunt

end Direct.Anchor
