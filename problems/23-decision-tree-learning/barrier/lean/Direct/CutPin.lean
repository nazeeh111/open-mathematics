import Direct.CutReplace

/-! Find a single good fixing and realise its comparator on the retained coordinates. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I] [Fintype I]

theorem by_tail (f : Word I → Bool) (D : Finset I) :
    changes f D = ∑ y, err f (fun x => f (mixer D x y)) Set.univ := by
  unfold changes pairs err mass points
  simp only [Finset.card_filter, Fintype.sum_prod_type_right,
    Set.mem_setOf_eq,Set.mem_univ,true_and]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases e : f x = f (mixer D x y) <;> simp [e]

theorem avg_pin (f : Word I → Bool) (D : Finset I) {k a : ℕ}
    (h : k * changes f D ≤ space I * a) :
    ∃ z, k * err f (fun x => f (mixer D x z)) Set.univ ≤ a := by
  by_contra! all
  have strict := Finset.sum_lt_sum_of_nonempty
    (s := (univ : Finset (Word I))) univ_nonempty
    (fun y _ => all y)
  rw [by_tail,Finset.mul_sum] at h
  rw [sum_const,smul_eq_mul,card_univ] at strict
  exact (not_lt_of_ge h) strict

variable {H U : Finset I} {B : Set (Word I)} {f : Word I → Bool}

def Core (f : Word I → Bool) (U : Finset I) (B : Set (Word I)) :=
  ∀ x, x ∉ B → ∀ y, (∀ j ∈ U, x j = y j) → f x = f y

theorem finish_tail (core : Core f U B) (H : Finset I) :
    changes f (univ \ H) ≤ changes f (U \ H) + space I * mass B := by
  rw [← mixer_count (U \ H)]
  apply pairs_cover
  intro x y ne
  by_cases e : f x = f (mixer (U \ H) x y)
  · right
    by_contra h
    apply ne
    refine e.trans (core _ h _ ?_)
    intro j m
    simp [mixer,m]
  · exact Or.inl e

theorem outside (core : Core f U B) {i : I} (h : i ∉ U) :
    mass (switched f i) ≤ mass B := by
  apply mass_le
  intro x m
  by_contra b
  apply m
  exact core x b _ fun j n =>
    (Function.update_of_ne (show j ≠ i from fun e => h (e ▸ n)) _ _).symm

theorem good_fix (core : Core f U B) {k a : ℕ}
    (h : k * ((∑ i ∈ U \ H, mass (switched f i)) + mass B) ≤ a) :
    ∃ z, k * err f (fun x => f (mixer (univ \ H) x z)) Set.univ ≤ a := by
  apply avg_pin
  calc
    _ ≤ k * (space I * (∑ i ∈ U \ H, mass (switched f i)) + space I * mass B) :=
      Nat.mul_le_mul_left k ((finish_tail core H).trans
        (Nat.add_le_add_right (hybrid _ _) _))
    _ = space I * (k * ((∑ i ∈ U \ H, mass (switched f i)) + mass B)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- A single arbitrary tree may witness rank, independently of the
one used to find the concentrated set of tests. -/
def frozen (H : Finset I) (z : Word I) : Budget.Tree I → Budget.Tree I
  | .leaf b => .leaf b
  | .ask i l u => if i ∈ H then .ask i (frozen H z l) (frozen H z u)
      else if z i then frozen H z u else frozen H z l

omit [Fintype I] in
theorem frozen_shape (t : Budget.Tree I) (H : Finset I) (z : Word I) :
    (frozen H z t).only (· ∈ H) ∧ (frozen H z t).rank ≤ t.rank := by
  induction t with
  | leaf b => exact ⟨trivial,le_rfl⟩
  | ask i l u left right =>
    rw [frozen,Budget.Tree.rank]
    have a := sides l.rank u.rank
    split
    · rename_i h
      exact ⟨⟨h,left.1,right.1⟩,combine_mono left.2 right.2⟩
    · split
      · exact ⟨right.1,right.2.trans a.2.1⟩
      · exact ⟨left.1,left.2.trans a.1⟩

theorem frozen_eval (t : Budget.Tree I) (H : Finset I) (x z : Word I) :
    (frozen H z t).read x = t.read (mixer (univ \ H) x z) := by
  induction t with
  | leaf b => rfl
  | ask i l u left right =>
    by_cases h : i ∈ H
    · simp [frozen,h,Budget.Tree.read,left,right,mixer]
    · cases e : z i <;> simp [frozen,h,e,Budget.Tree.read,left,right,mixer]

theorem frozen_fits (t : Budget.Tree I) (H : Finset I) (z : Word I) {r : ℕ}
    (cap : t.rank ≤ r) : fits H Set.univ
      (fun x => t.read (mixer (univ \ H) x z)) r := by
  obtain ⟨vars,bd⟩ := frozen_shape t H z
  exact ⟨_,vars,bd.trans cap,fun x _ => frozen_eval _ _ x _⟩

end Direct.Cut
