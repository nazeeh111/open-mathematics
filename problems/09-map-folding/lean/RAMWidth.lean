import RAMRange

/-!
# Simulating every instruction with finite words

Use `Expr.peak` to certify a whole expression. Even the operands of
an unselected branch and the address of a failed read are checked.
-/
namespace Morgan.Chart.RAM.Expr
open Bound

def Fits {α : Type} (x : α) (m : Nat) := ∀ h : α=Nat, cast h x ≤ m

private theorem number {x m : Nat} : Fits x m ↔ x ≤ m :=
  ⟨fun h => h rfl,fun h e => by simpa using h⟩

private theorem boolean (v : Bool) (m : Nat) : Fits v m := by
  intro eq
  have h : ∀ x y z : Bool, x=y ∨ y=z ∨ z=x := by decide
  rw [eq] at h
  have := h 0 1 2
  simp at this

private theorem bigger {α} {x : α} {m n} (h : Fits x m) (l : m≤n) : Fits x n :=
  fun e => Nat.le_trans (h e) l

def clip (d x : Nat) := x % (2^d)

private theorem unchanged {d x : Nat} (l : x < 2^d) : clip d x = x :=
  Nat.mod_eq_of_lt l

private theorem both {a b : Bound} {n z : Nat} (h : (a.join b).atSize (n+1)<z) :
    a.atSize (n+1)<z ∧ b.atSize (n+1)<z :=
  ⟨Nat.lt_of_le_of_lt (left (by omega) _ _) h,Nat.lt_of_le_of_lt (right (by omega) _ _) h⟩

theorem precise {c : Bool} {α : Type} (e : Expr c α) (s : Frame)
    {d : Nat} (r : Window s) (u : e.peak.atSize (s.w.size+1) < 2^d) :
    e.eval (clip d) s = e.run s ∧ Fits (e.run s) (e.result.atSize (s.w.size+1)) := by
  induction e generalizing s with
  | lit n =>
    simp only [peak,Bound.atSize,Nat.pow_zero,Nat.mul_one] at u
    refine ⟨unchanged u,number.mpr ?_⟩
    simp only [result,Bound.atSize,Nat.pow_zero,Nat.mul_one,run,eval,id,Nat.le_refl]
  | reg a => exact ⟨rfl,number.mpr (a.small r)⟩
  | pos => exact ⟨rfl,boolean _ _⟩
  | read f i ih =>
    rw [peak] at u
    have a := ih s r (both u).2
    refine ⟨?_,number.mpr (f.small s (i.run s))⟩
    simp only [run,eval,a.1]
  | op f x y ihx ihy =>
    rw [peak] at u
    have a := ihx s r (both (both u).2).1
    have z := ihy s r (both (both u).2).2
    have t := op_bound (by omega) f (number.mp a.2) (number.mp z.2)
    refine ⟨?_,number.mpr t⟩
    change clip d (f.act (x.eval (clip d) s) (y.eval (clip d) s)) = f.act (x.run s) (y.run s)
    rw [a.1,z.1,unchanged (Nat.lt_of_le_of_lt t (both u).1)]
  | test x ih =>
    rw [peak] at u
    have a := ih s r (both u).2
    refine ⟨?_,boolean _ _⟩
    simp only [run,eval,a.1]
  | bit x ih =>
    rw [peak] at u
    have a := ih s r (both u).2
    refine ⟨?_,number.mpr ?_⟩
    · simp only [run,eval,a.1]
    simpa only [run,eval,result,Bound.bit,Bound.atSize,Nat.pow_zero,Nat.mul_one] using
      Bool.toNat_le (x.run s)
  | mux t x y iht ihx ihy =>
    rw [peak] at u
    have a := iht s r (both u).1
    have z := ihx s r (both (both u).2).1
    have v := ihy s r (both (both u).2).2
    constructor
    · simp only [run,eval,a.1,z.1,v.1]
    rw [result]
    change Fits (if t.run s then x.run s else y.run s) _
    split
    · exact bigger z.2 (left (by omega) _ _)
    exact bigger v.2 (right (by omega) _ _)
  | any n f ihn ihf =>
    rw [peak] at u
    have a := ihn s r (both (both u).2).1
    have h (i) (l : i<min (n.run s) (span s.w+1)) :=
      (ihf (s.atIndex i) (r.index (by omega)) (both (both u).2).2).1
    refine ⟨?_,boolean _ _⟩
    apply Bool.eq_iff_iff.mpr
    simp only [run,eval,a.1,scan_true]
    exact exists_congr fun i => and_congr_right fun l => by rw [h i l];rfl

end Morgan.Chart.RAM.Expr
