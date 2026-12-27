import Boundary

/- A certificate consists of implications with two rules.
   This layer of the proof also works for a finite table with
   arbitrary indices and repeated tests. -/
namespace Boundary

inductive Literal where
  | yes : Nat → Literal
  | no : Nat → Literal

open Literal

variable {n : Nat} {I : Type}

def means (N : Layer n) : Literal → Prop
  | yes k => N.uses k
  | no k => ¬ N.uses k

inductive Path (S : I → Test n) : Literal → Literal → Prop where
  | left (k : Nat) : Path S (yes k) (no (k+1))
  | right (k : Nat) : Path S (yes (k+1)) (no k)
  | cross (u v : I) (same : (S u).a = (S v).a) (diff : (S u).b ≠ (S v).b) :
      Path S (no (S u).k) (yes (S v).k)
  | trans {a b c} : Path S a b → Path S b c → Path S a c

theorem sound {S : I → Test n} (M N : Layer n) (h : ∀ u, Solves M N (S u))
    {a b : Literal} (p : Path S a b) : means N a → means N b := by
  induction p with
  | left k => exact independent N k
  | right k => exact fun yesB yesA => independent N k yesA yesB
  | cross u v eq ne =>
    exact fun hn => (conflict M N _ _ (h u) (h v) eq ne).resolve_left hn
  | trans _ _ ih jh => exact fun x => jh (ih x)

theorem refute {S : I → Test n} (k : Nat)
    (p : Path S (yes k) (no k)) (q : Path S (no k) (yes k))
    (M N : Layer n) : ¬ ∀ u, Solves M N (S u) := by
  intro h
  have a : ¬ N.uses k := fun v => sound M N h p v v
  exact a (sound M N h q a)

end Boundary
