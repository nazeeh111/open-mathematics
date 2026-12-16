import Direct.OracleGrow

/-! A complete learner expressed using finite oracle tests. A segment
reads all coordinates in its list before choosing the continuation. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Oracle
variable {I : Type} [DecidableEq I]

def height : UniformBarrier.Tree I → ℕ
  | .leaf _ => 0
  | .ask _ t u => 1 + max (height t) (height u)

omit [DecidableEq I] in
theorem number (t : UniformBarrier.Tree I) : t.leaves ≤ 2^height t := by
  induction t with
  | leaf => simp [UniformBarrier.Tree.leaves,height]
  | ask _ t u ht hu =>
    simp only [UniformBarrier.Tree.leaves,height,pow_add,pow_one,two_mul]
    exact Nat.add_le_add (ht.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (hu.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

def segment (cont : Input I → UniformBarrier.Tree I) (start : Input I) : List I → UniformBarrier.Tree I
  | [] => cont start
  | i::xs => .ask i (segment cont (Function.update start i false) xs)
      (segment cont (Function.update start i true) xs)

theorem segment_run (cont : Input I → UniformBarrier.Tree I) (start x : Input I) (xs : List I) :
    (segment cont start xs).run x = (cont (fixBits xs.toFinset x start)).run x := by
  induction xs generalizing start with
  | nil =>
    have eq : fixBits ([] : List I).toFinset x start = start := by
      funext j; simp [fixBits]
    rw [eq]; rfl
  | cons i xs ih =>
    have eq : fixBits (i::xs).toFinset x start =
        fixBits xs.toFinset x (Function.update start i (x i)) := by
      funext j
      by_cases same : j = i <;> simp [fixBits,same,Function.update]
    rw [eq,segment,UniformBarrier.Tree.run]
    cases x i <;> simp [ih]

theorem segment_cost (cont : Input I → UniformBarrier.Tree I) (start : Input I)
    (xs : List I) (b : ℕ) (bound : ∀ y, height (cont y) ≤ b) :
    height (segment cont start xs) ≤ xs.length + b := by
  induction xs generalizing start with
  | nil => simpa [segment] using bound start
  | cons i xs ih =>
    rw [segment,height,List.length_cons]
    have both := max_le (ih (Function.update start i false)) (ih (Function.update start i true))
    omega

variable [Fintype I] {d : ℕ}
def learn (z : Tape I d) (f : Fn I) : ℕ → UniformBarrier.Tree I
  | 0 => .leaf (f (fun _ => false))
  | b+1 =>
    let S := grow z f d
    if S = ∅ then .leaf (f (fun _ => false))
    else segment (fun y => learn z (pin S y f) b) (fun _ => false) S.toList

theorem depth (z : Tape I d) (f : Fn I) (b : ℕ) :
    height (learn z f b) ≤ d*b := by
  induction b generalizing f with
  | zero => simp [learn,height]
  | succ b ih =>
    rw [learn]
    try dsimp only
    split
    · simp [height]
    · refine (segment_cost _ _ _ _ (fun _ => ih _)).trans ?_
      rw [length_toList,Nat.mul_succ,add_comm (d*b)]
      exact Nat.add_le_add_right (grow_card z f d) _

def Closed (z : Tape I d) (f : Fn I) : Prop :=
  ∀ S y, Honest z (family (pin S y f) d)

theorem descend {z : Tape I d} {f : Fn I} (h : Closed z f) (S : Finset I) (y : Input I) :
    Closed z (pin S y f) := by
  intro T w
  rw [commuteFix]
  exact h _ _

theorem recognize {z : Tape I d} {f : Fn I} (h : Closed z f) :
    Honest z (family f d) := by
  have eq : pin ∅ (fun _ => false) f = f := by
    funext x
    have step : fixBits ∅ (fun _ => false) x = x := by funext j; simp [fixBits]
    rw [pin,step]
  simpa only [eq] using h ∅ (fun _ => false)

omit [Fintype I] in
theorem restrict_run {S : Finset I} (start x : Input I) (f : Fn I) :
    pin S (fixBits S x start) f x = f x := by
  unfold pin
  congr 1
  funext j
  by_cases v : j ∈ S <;> simp [fixBits,v]

end Direct.Oracle
