import SubSheet
import ArmWalk
import PairCalibration

namespace Morgan.Bank
open Comb ThreeRows.Rectangles

private theorem okForward (a b x y p q h t : Bool)
    (s : b = if p = q then !a else a)
    (u : h = (x == a)) (v : y = lowerDir p q x) :
    b = (if flipIf t p = flipIf t q then !a else a) ∧
    h = (x == a) ∧ y = lowerDir (flipIf t p) (flipIf t q) x := by
  subst b; subst y; subst h
  cases p <;> cases q <;> cases t <;> exact ⟨rfl,rfl,rfl⟩

private theorem okBack (a b x y p q h t : Bool)
    (s : b = if p = q then !a else a)
    (u : h = (x == a)) (v : y = lowerDir p q x) :
    a = (if flipIf t q = flipIf t p then !b else b) ∧
    opposite p q h = ((!x) == b) ∧ (!y) = lowerDir (flipIf t q) (flipIf t p) (!x) := by
  subst b; subst y; subst h
  cases p <;> cases q <;> cases t <;> cases x <;> cases a <;> exact ⟨rfl,rfl,rfl⟩

variable {v : Strip} {m : Sheet} {k : Nat}

theorem agreeRight (g : Agrees m v) (b : k < v.n) :
    Agrees (sub m (v.n-k) (fun i => k+i)) (right v k) := by
  have h (i : Nat) (hi : i+1 < v.n-k) :=
    okForward _ _ _ _ _ _ _ (v.dir k) (g.same (k+i) (by omega)) (g.top (k+i) (by omega))
      (g.bottom (k+i) (by omega))
  refine ⟨g.rows,rfl,by change 0 < v.n-k; omega,?_,?_,?_⟩
  · intro i z
    simpa [sub,right,Nat.add_assoc] using (h i z).1
  · intro i z
    simpa [sub,right,Nat.add_assoc] using (h i z).2.1
  intro i z
  simpa [sub,right,Nat.add_assoc] using (h i z).2.2

theorem agreeLeft (g : Agrees m v) (b : k < v.n) :
    Agrees (sub m (k+1) (fun i => k-i)) (left v k) := by
  have h (i : Nat) (hi : i+1 < k+1) :=
    okBack _ _ _ _ _ _ _ (v.dir k) (g.same (k-i-1) (by omega)) (g.top (k-i-1) (by omega))
      (g.bottom (k-i-1) (by omega))
  refine ⟨g.rows,rfl,Nat.zero_lt_succ k,?_,?_,?_⟩
  · intro i z
    change i+1 < k+1 at z
    simpa [sub,left,← Nat.sub_sub,show k-i-1+1=k-i by omega] using (h i z).1
  · intro i z
    change i+1 < k+1 at z
    simpa [sub,left,← Nat.sub_sub,show k-i-1+1=k-i by omega,
      show ¬k-i<k-i-1 by omega] using (h i z).2.1
  intro i z
  change i+1 < k+1 at z
  simpa [sub,left,← Nat.sub_sub,show k-i-1+1=k-i by omega,
      show ¬k-i<k-i-1 by omega] using (h i z).2.2

end Morgan.Bank
