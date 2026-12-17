import Direct.DepthPoint
import Direct.DepthExact

/-! Exact maximum number of reasons at a single input. Flipping any
subset of variables merely exchanges branches in a realizing tree. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth.Point

set_option maxHeartbeats 1800000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fn I} {d : ℕ}
    {b : Bool} {x : Input I} {S : Finset I}

def anchor (x y : Input I) : Input I := fun i => if x i then y i else !(y i)

def oriented (x : Input I) : UniformBarrier.Tree I → UniformBarrier.Tree I
  | .leaf b => .leaf b
  | .ask i L R =>
    if x i then .ask i (oriented x L) (oriented x R)
    else .ask i (oriented x R) (oriented x L)

omit [DecidableEq I] [Fintype I] in
theorem orientation (x y : Input I) (t : UniformBarrier.Tree I) :
    (oriented x t).run y = t.run (anchor x y) ∧ height (oriented x t) = height t := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | ask i L R l r =>
    cases eq : x i <;> cases e : y i <;>
      simp [oriented,eq,UniformBarrier.Tree.run,height,e,l.1,l.2,r.1,r.2,anchor,max_comm]

omit [DecidableEq I] [Fintype I] in
theorem change (t : UniformBarrier.Tree I) (x : Input I) (S : Finset I) :
    Mono t.run S x ↔ Mono (oriented x t).run S (fun _ => true) := by
  have ord : anchor x (fun _ => true) = x := by
    funext i
    cases e : x i <;> simp [anchor,e]
  constructor
  · intro h y same
    rw [(orientation _ _ _).1,(orientation _ _ _).1,ord]
    exact h _ (fun i hi => by cases e : x i <;> simp [anchor,same _ hi,e])
  intro h y same
  have e : Agrees S (anchor x y) (fun _ => true) := by
    intro i hi
    cases b : x i <;> simp [anchor,same i hi,b]
  have undo : anchor x (anchor x y) = y := by
    funext i
    cases b : x i <;> simp [anchor,b]
  have eq := h _ e
  rwa [(orientation _ _ _).1,(orientation _ _ _).1,undo,ord] at eq

theorem transport (t : UniformBarrier.Tree I) (x : Input I) :
    reasons t.run x = reasons (oriented x t).run (fun _ => true) := by
  ext S
  simp only [reasons,mem_filter,Prime,← change]

theorem unit_low (n : ℕ) : 1 ≤ best unit (n+1) := by
  rw [best]
  have pos : ∀ b, 0 ≤ unit b := by intro b; cases b <;> simp [unit]
  exact le_trans (le_add_of_nonneg_left (best_nonneg pos n) :
    unit true ≤ best unit n + unit true) (le_max_left _ _)

def peak : ℕ → ℕ
  | 0 => 1
  | n+1 => peak n * (peak n + 1)

theorem value (n : ℕ) : best unit (n+1) = peak n := by
  induction n with
  | zero => norm_num [best,unit,peak]
  | succ n ih =>
    have low := unit_low n
    rw [ih] at low
    rw [best,ih,peak,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    change max ((peak n:ℝ)+1) ((peak n:ℝ)^2+(1+0)*peak n) = _
    rw [max_eq_right (by nlinarith)]
    ring

theorem point_bound (t : UniformBarrier.Tree I) (x : Input I) (h : height t ≤ d+1) :
    (reasons t.run x).card ≤ peak d := by
  rw [transport t x,image_size]
  let y : Input I := fun _ => true
  let f := (oriented x t).run
  have cost : Selector.weight unit f (f y) ≤ best unit (d+1) := by
    by_cases a : Avoid f (f y)
    · have r : Realized (d+1) f := ⟨oriented x t,((orientation x y t).2.le.trans h),rfl⟩
      exact upper I unit (by intro b;cases b <;> simp [unit])
        (by norm_num [unit]) _ r a (all_valid _ _)
    exact le_trans (mono_bound unit a (all_valid _ _)) (unit_low _)
  rw [countAt,value] at cost
  exact_mod_cast cost

theorem attains (d : ℕ) :
    ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I) (t : UniformBarrier.Tree I),
      height t ≤ d+1 ∧ (reasons t.run (fun _ => true)).card = peak d := by
  obtain ⟨I,dec,fin,f,⟨t,cap,rfl⟩,_,eq⟩ := Selector.optimal unit
    (by intro b;cases b <;> simp [unit]) (by norm_num [unit]) true (d+1)
  rw [countAt,value] at eq
  have high : (1:ℝ) ≤ peak d := by rw [← value];exact unit_low d
  have nonempty : (through t.run true (fun _ => true)).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,Nat.cast_zero] at eq
    linarith
  obtain ⟨p,h⟩ := nonempty
  obtain ⟨mem,same⟩ := mem_filter.mp h
  have pred : t.run (fun _ => true) = true := (all_valid t.run true).2 p mem |>.demands _ same
  refine ⟨I,dec,fin,t,cap,?_⟩
  rw [image_size,pred]
  exact_mod_cast eq

end Direct.Primes.Depth.Point
