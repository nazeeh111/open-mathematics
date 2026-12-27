import Monotone.Direction

/-! Exact one-sided prices for a disjoint OR. The lower bound
allows arbitrary interleaving of tests. The matching construction
replaces every zero leaf, charging all repeated continuations. -/
namespace CubeTree.Serial
open Tree hiding count
open Cone Direction
variable {I J : Type}

def models (P : Partial I) (Q : Partial J) (t : Tree (I ⊕ J)) : Prop :=
  ∀ x y a b, P x a → Q y b → t.eval (Sum.elim x y) = (a || b)

theorem product {t : Tree (I ⊕ J)} {P : Partial I} {Q : Partial J}
    (hp : Slot.fits P) (hq : Slot.fits Q) (ok : models P Q t) :
    price false P * price false Q ≤ count false t := by
  induction t generalizing P Q with
  | leaf z =>
    by_cases ph : has P false
    · by_cases qh : has Q false
      · obtain ⟨x,hx⟩ := ph
        obtain ⟨y,hy⟩ := qh
        have e : z = false := ok x y false false hx hy
        subst z
        have p : price false P ≤ 1 := by
          apply Direction.unit
          intro u a hu
          cases a
          · rfl
          · have h : false = true := ok u y true false hu hy
            contradiction
        have q : price false Q ≤ 1 := by
          apply Direction.unit
          intro v b hv
          cases b
          · rfl
          · have h : false = true := ok x v false true hx hv
            contradiction
        exact Nat.mul_le_mul p q
      · have h := mt (Direction.positive hq).mp qh
        have zq : price false Q = 0 := by omega
        simp [zq]
    · have h := mt (Direction.positive hp).mp ph
      have zp : price false P = 0 := by omega
      simp [zp]
  | ask i l r hl hr =>
    rw [Direction.count]
    cases i with
    | inl j =>
      have a : models (cut P j false) Q l := by
        intro x y u v h g
        have e := ok x y u v h.1 g
        simpa only [eval, Sum.elim_inl, h.2, Bool.false_eq_true, if_false] using e
      have b : models (cut P j true) Q r := by
        intro x y u v h g
        have e := ok x y u v h.1 g
        simpa only [eval, Sum.elim_inl, h.2, if_true] using e
      apply (Nat.mul_le_mul_right _ (Direction.split false hp j)).trans
      rw [Nat.add_mul]
      exact Nat.add_le_add (hl (Slot.restrict hp j false).1 hq a)
        (hr (Slot.restrict hp j true).1 hq b)
    | inr j =>
      have a : models P (cut Q j false) l := by
        intro x y u v h g
        have e := ok x y u v h g.1
        simpa only [eval, Sum.elim_inr, g.2, Bool.false_eq_true, if_false] using e
      have b : models P (cut Q j true) r := by
        intro x y u v h g
        have e := ok x y u v h g.1
        simpa only [eval, Sum.elim_inr, g.2, if_true] using e
      apply (Nat.mul_le_mul_left _ (Direction.split false hq j)).trans
      rw [Nat.mul_add]
      exact Nat.add_le_add (hl hp (Slot.restrict hq j false).1 a)
        (hr hp (Slot.restrict hq j true).1 b)

def rightTree (I : Type) : Tree J → Tree (I ⊕ J)
  | .leaf z => .leaf z
  | .ask j l r => .ask (.inr j) (rightTree I l) (rightTree I r)

def combine : Tree I → Tree J → Tree (I ⊕ J)
  | .leaf true, _ => .leaf true
  | .leaf false, t => rightTree I t
  | .ask i l r, t => .ask (.inl i) (combine l t) (combine r t)

theorem right_counts (I : Type) (z : Bool) (v : Tree J) :
    count z (rightTree I v) = count z v := by
  induction v with
  | leaf => rfl
  | ask i l r a b => simp only [rightTree, count, a, b]

theorem right_eval (u : I → Bool) (v : J → Bool) (t : Tree J) :
    (rightTree I t).eval (Sum.elim u v) = t.eval v := by
  induction t with
  | leaf => rfl
  | ask i l r a b => simp only [rightTree, eval, Sum.elim_inr, a, b]

theorem correct (p : Tree I) (q : Tree J) (x : I → Bool) (y : J → Bool) :
    (combine p q).eval (Sum.elim x y) = (p.eval x || q.eval y) := by
  induction p with
  | leaf z => cases z <;> simp [combine, right_eval, eval]
  | ask i l r a b =>
    simp only [combine, eval, Sum.elim_inl, a, b]
    split <;> rfl

theorem zeros (p : Tree I) (q : Tree J) :
    count false (combine p q) = count false p * count false q := by
  induction p with
  | leaf z => cases z <;> simp [combine, right_counts, count]
  | ask i l r a b => simp only [combine, count, a, b, Nat.add_mul]

theorem ones (p : Tree I) (q : Tree J) :
    count true (combine p q) = count true p + count false p * count true q := by
  induction p with
  | leaf z => cases z <;> simp [combine, right_counts, count]
  | ask i l r a b =>
    simp only [combine, count, a, b, Nat.add_mul]
    omega

theorem charge (p : Tree I) (q : Tree J) (m n : ℕ)
    (liveQ : 1 ≤ count false q)
    (hp : count true p ≤ m * count false p) (hq : count true q ≤ n * count false q) :
    count true (combine p q) ≤ (m+n)*count false (combine p q) := by
  rw [ones, zeros]
  calc
    _ ≤ (m*count false p)*count false q + count false p * (n*count false q) :=
      Nat.add_le_add (hp.trans (Nat.le_mul_of_pos_right _ liveQ)) (Nat.mul_le_mul_left _ hq)
    _ = _ := by ring

theorem optimal {P : Partial I} {Q : Partial J} (hp : Slot.fits P) (hq : Slot.fits Q) :
    ∃ t, models P Q t ∧ count false t = price false P * price false Q ∧
      ∀ u, models P Q u → count false t ≤ count false u := by
  obtain ⟨a,pa,ea⟩ := Direction.minimum false hp
  obtain ⟨b,pb,eb⟩ := Direction.minimum false hq
  refine ⟨combine a b,?_,?_,?_⟩
  · intro x y u v hx hy
    rw [correct, pa _ _ hx, pb _ _ hy]
  · rw [zeros, ea, eb]
  · intro u hu
    rw [zeros, ea, eb]
    exact product hp hq hu

end CubeTree.Serial
