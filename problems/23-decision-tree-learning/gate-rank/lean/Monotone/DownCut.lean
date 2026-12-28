import Monotone.Direction
import Mathlib.Tactic.Ring

/-! A cut of a decreasing subset of the cube. 'none' means outside the
set. The two Boolean colors partition its vertices. The inequality
counts actual edges, with no probability-space hypotheses. -/
namespace CubeTree.DownCut

def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Word n

abbrev Paint (n : ℕ) := Word n → Option Bool

def total : (n : ℕ) → (Word n → ℕ) → ℕ
  | 0, f => f ()
  | n+1, f => total n (fun x => f (false,x)) + total n (fun x => f (true,x))

def mass (c : Bool) (n : ℕ) (f : Paint n) :=
  total n (fun x => if f x = some c then 1 else 0)

def down : (n : ℕ) → Paint n → Prop
  | 0, _ => True
  | n+1, f =>
      down n (fun x => f (false,x)) ∧ down n (fun x => f (true,x)) ∧
      ∀ x : Word n, f (true,x) ≠ none → f (false,x) ≠ none

def cross (u v : Option Bool) :=
  if u ≠ none ∧ v ≠ none ∧ u ≠ v then 1 else 0

def edges : (n : ℕ) → Paint n → ℕ
  | 0, _ => 0
  | n+1, f =>
      edges n (fun x => f (false,x)) + edges n (fun x => f (true,x)) +
        total n (fun x => cross (f (false,x)) (f (true,x)))

theorem size (c : Bool) (n : ℕ) (f : Paint n) : mass c n f ≤ 2^n := by
  induction n with
  | zero =>
    simp only [mass,total,pow_zero]
    split <;> omega
  | succ n ih =>
    have a := ih (fun x => f (false,x))
    have b := ih (fun x => f (true,x))
    rw [pow_succ,Nat.mul_two]
    exact Nat.add_le_add a b

theorem collect (n : ℕ) (x y z : Word n → ℕ) (h : ∀ w, x w ≤ y w + z w) :
    total n x ≤ total n y + total n z := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    have block (b : Bool) := ih (fun w => x (b,w)) (fun w => y (b,w))
      (fun w => z (b,w)) (fun w => h (b,w))
    simp only [total]
    have e := block false
    have d := block true
    omega

theorem growth (n : ℕ) (u v : Paint n)
    (lower : ∀ x, v x ≠ none → u x ≠ none) (c : Bool) :
    mass c n v ≤ mass c n u + total n (fun x => cross (u x) (v x)) := by
  apply collect
  intro x
  have hx := lower x
  generalize u x = a at hx ⊢
  generalize v x = b at hx ⊢
  cases a with
  | none =>
    cases b <;> simp_all [cross]
  | some i =>
    cases b with
    | none => simp
    | some j => cases i <;> cases j <;> cases c <;> decide

theorem layer {a b c d M Z : ℕ}
    (ua : a ≤ M) (uc : c ≤ M) (p : b ≤ a+Z) (q : d ≤ c+Z) :
    (a+b)*(c+d) ≤ 2*a*c + 2*b*d + M*Z := by
  rcases le_total b a with x|x <;> rcases le_total d c with y|y
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le x
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le y
    nlinarith [Nat.zero_le (r*s), Nat.zero_le (M*Z)]
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le x
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le y
    have h := Nat.mul_le_mul (show r ≤ M by omega) (show s ≤ Z by omega)
    nlinarith only [h]
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le x
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le y
    have h := Nat.mul_le_mul (show s ≤ M by omega) (show r ≤ Z by omega)
    nlinarith only [h]
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le x
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le y
    nlinarith [Nat.zero_le (r*s), Nat.zero_le (M*Z)]

theorem cut (n : ℕ) (f : Paint n) (h : down n f) :
    2*mass false n f * mass true n f ≤ 2^n * edges n f := by
  induction n with
  | zero =>
    simp only [mass,total,edges]
    cases f () with
    | none => simp
    | some c => cases c <;> simp
  | succ n ih =>
    let u : Paint n := fun x => f (false,x)
    let v : Paint n := fun x => f (true,x)
    obtain ⟨hu,hv,ord⟩ := h
    have left := ih u hu
    have right := ih v hv
    have both := layer (size false n u) (size true n u)
      (growth n u v ord false) (growth n u v ord true)
    have sum (c : Bool) : mass c (n+1) f = mass c n u + mass c n v := rfl
    rw [sum,sum,edges,pow_succ]
    change _ ≤ 2^n * 2 * (edges n u + edges n v +
      total n (fun x => cross (u x) (v x)))
    linarith only [left,right,both]

end CubeTree.DownCut
