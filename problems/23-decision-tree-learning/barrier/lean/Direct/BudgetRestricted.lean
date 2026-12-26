import Direct.BudgetCompose

/-! Continuing inside a block or reaching one of its two constant answers. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {F : Family I J} {i : I} {j : J} {law : (I → Bool) → Bool → Prop}
    {l r : Tree (I × J)}

theorem Tree.fixed_input {D : Type} [DecidableEq D] (t : Tree D) (i : D)
    (a : t.only (· ≠ i)) (z : D → Bool) (b : Bool) :
    t.read (Function.update z i b) = t.read z := by
  apply Tree.read_agree
  exact t.only_mono a (fun k ne => Function.update_of_ne ne _ _)

theorem children (fr : (Tree.ask (i,j) l r).fresh)
    (h : Separates F law (.ask (i,j) l r)) :
    Separates (cut F i j false) law l ∧ Separates (cut F i j true) law r := by
  rw [Tree.fresh] at fr
  constructor
  · intro z
    rw [labels_pin]
    simpa only [Tree.read,Function.update_self,Bool.false_eq_true,if_false,
      l.fixed_input (i,j) fr.2.2.1 z false] using h (Function.update z (i,j) false)
  · intro z
    rw [labels_pin]
    simpa only [Tree.read,Function.update_self,if_true,
      r.fixed_input (i,j) fr.2.2.2 z true] using h (Function.update z (i,j) true)

omit [DecidableEq J] in
theorem both_outputs {f : (J → Bool) → Bool} (live : 0 < best f) (c : Bool) :
    ∃ x, f x = c := by
  by_contra! contra
  have all : ∀ x, f x = !c := by
    intro x
    have neq := contra x
    cases t : f x <;> cases c <;> simp_all
  have d := zero_best (!c) all
  omega

theorem realize (b : Bool) (a : 0 < best (pin (F i) j b)) (z : I × J → Bool) :
    ∃ y, labels (cut F i j b) y = labels F z := by
  obtain ⟨x,h⟩ := both_outputs a (labels F z i)
  let y : I × J → Bool := fun p => if p.1 = i then x p.2 else z p
  refine ⟨y, ?_⟩
  funext k
  by_cases e : k = i
  · subst k
    simpa only [labels, cut_self, y, if_true] using h
  simp [labels, cut, y, e]

theorem lift_open (rep : ∀ k, Represented (F k)) (b : Bool)
    (pos : 0 < best (pin (F i) j b)) {n r d : ℕ}
    (sub : Strategy (cut F i j b) law n)
    (pay : best (F i) ≤ best (pin (F i) j b) + d)
    (space : n+d ≤ r) : Strategy F law r := by
  obtain ⟨t,ft,u,c,q⟩ := sub
  refine ⟨t,ft,t.only_mono u (cut_live _ _ _ _ rep),?_,?_⟩
  · have e : price F i ≤ price (cut F i j b) i + d := by
      rw [price,price,cut_self]
      omega
    have h : ∀ k, k ≠ i → price F k ≤ price (cut F i j b) k := by
      intro k h
      simp [price,cut,h]
    exact (t.weight_raise ft i e h).trans ((Nat.add_le_add_right c d).trans space)
  · intro z
    obtain ⟨y,hy⟩ := realize b pos z
    simpa only [hy] using q y

theorem lift_closed (rep : ∀ k, Represented (F k)) (b : Bool)
    (zero : best (pin (F i) j b) = 0) {n : ℕ}
    (sub : Strategy (cut F i j b) law n) :
    ∃ t : Tree I, t.fresh ∧ t.only (live F) ∧ t.only (· ≠ i) ∧
      t.weight (price F) ≤ n ∧
      ∀ z, z (i,j) = b → law (labels F z) (t.read (labels F z)) := by
  obtain ⟨t,ft,u,c,q⟩ := sub
  have miss : t.only (· ≠ i) := by
    apply t.only_mono u
    intro k h e
    subst k
    simp [live, cut, zero] at h
  refine ⟨t,ft,t.only_mono u (cut_live _ _ _ _ rep),miss,?_,?_⟩
  · refine (t.weight_mono (v := price (cut F i j b)) ?_).trans c
    apply t.only_mono miss
    intro k ne
    simp [price, cut, ne]
  · intro z h
    simpa only [labels_pin, ← h, Function.update_eq_self] using q z

end Direct.Budget
