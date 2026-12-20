import Reconnect

/-! The two-edge cuts in the interior W between the two pairs of ends.
    Each mark is located by the ends of the edge carrying it in J. -/
namespace Removal.Marks
open Removal
variable {V : Type}

def Small (E : List (Edge V)) (p q : Edge V) (x : Shore V) : Prop :=
  cut x E = 2 ∧ x p.1 = true ∧ x p.2 = true ∧ x q.1 = false ∧ x q.2 = false

def Interior (E : List (Edge V)) (p q : Edge V) : Prop :=
  ∀ x : Shore V, (∃ v, x v = true) →
    x p.1 = false → x p.2 = false → x q.1 = false → x q.2 = false → 4 ≤ cut x E

def Sub (x y : Shore V) := ∀ z, x z = true → y z = true

def Inside (x : Shore V) (b : Bool) (e : Edge V) := x e.1 = b ∧ x e.2 = b

variable {E : List (Edge V)} {p q : Edge V} {x y : Shore V}

private theorem oneDiff (h : Interior E p q) (a : Small E p q x) (b : Small E p q y)
    (notSub : ¬ Sub x y) : 4 ≤ cut (diff x y) E := by
  apply h
  · unfold Sub at notSub
    obtain ⟨w,f⟩ := Classical.not_forall.mp notSub
    obtain ⟨s,t⟩ := Classical.not_imp.mp f
    exact ⟨w,by simp [diff,s,t]⟩
  · simp [diff,b.2.1]
  · simp [diff,b.2.2.1]
  · simp [diff,a.2.2.2.1]
  · simp [diff,a.2.2.2.2]

theorem nested (h : Interior E p q) (a : Small E p q x) (b : Small E p q y) :
    Sub x y ∨ Sub y x := by
  by_cases s : Sub x y
  · exact .inl s
  right
  apply Classical.byContradiction
  intro t
  have k := differenceFormula x y E
  rw [a.1,b.1] at k
  have := oneDiff h a b s
  have := oneDiff h b a t
  omega

private theorem transferIn {b : Bool} {e : Edge V}
    (s : Sub x y) (t : Inside (if b then x else y) b e) :
    Inside (if b then y else x) b e := by
  cases b
  · change Inside y false e at t
    change Inside x false e
    have ii (v : V) (f : y v = false) : x v = false := by
      cases c : x v with
      | false => rfl
      | true => exact Bool.noConfusion ((s v c).symm.trans f)
    exact ⟨ii _ t.1,ii _ t.2⟩
  · change Inside x true e at t
    exact ⟨s _ t.1,s _ t.2⟩

variable {I A B : Edge V → Prop}

/-- The two small cuts may be different. Every small cut nevertheless
    places some A-mark on its first side and a B-mark on the second. -/
theorem bothSides (h : Interior E p q)
    (rich : ∀ z, Small E p q z → ∀ b : Bool, ∃ e, I e ∧ Inside z b e)
    (a : Small E p q x) (b : Small E p q y)
    (sideA : ∀ e, I e → Inside x true e → A e)
    (sideB : ∀ e, I e → Inside y false e → B e)
    (z : Shore V) (c : Small E p q z) :
    (∃ e, I e ∧ A e ∧ Inside z true e) ∧ (∃ e, I e ∧ B e ∧ Inside z false e) := by
  constructor
  · rcases nested h a c with f | f
    · obtain ⟨e,m,u⟩ := rich x a true
      exact ⟨e,m,sideA e m u,transferIn (b := true) f u⟩
    · obtain ⟨e,m,u⟩ := rich z c true
      exact ⟨e,m,sideA e m (transferIn (b := true) f u),u⟩
  · rcases nested h b c with f | f
    · obtain ⟨e,m,u⟩ := rich z c false
      exact ⟨e,m,sideB e m (transferIn (b := false) f u),u⟩
    · obtain ⟨e,m,u⟩ := rich y b false
      exact ⟨e,m,sideB e m u,transferIn (b := false) f u⟩

end Removal.Marks
