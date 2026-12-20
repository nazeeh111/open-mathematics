import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral shifts and reflections

Operators are finite sums of translated and reflected input sequences.
A finite evaluator reduces a product by summing equal terms. Every
reduction preserves the action on arbitrary integer sequences.
-/

namespace Balance.Delay

abbrev Signals := ℕ → ℤ → ℤ

structure Key where
  i : ℕ
  rev : Bool
  d : ℤ
  deriving DecidableEq, Repr

abbrev Term := Key × ℤ
abbrev Row := List Term

def time (k : Key) (w x : ℤ) : ℤ := if k.rev then w-1-(x-k.d) else x-k.d

def eval (w : ℤ) (y : Signals) (x : ℤ) : Row → ℤ
  | [] => 0
  | (k,c) :: t => c * y k.i (time k w x) + eval w y x t

def keyProd (a b : Key) : Key :=
  ⟨b.i, a.rev ^^ b.rev, if a.rev then a.d - b.d else a.d + b.d⟩

lemma time_prod (a b : Key) (w x : ℤ) :
    time (keyProd a b) w x = time b w (time a w x) := by
  rcases a with ⟨i,r,d⟩
  rcases b with ⟨j,s,e⟩
  cases r <;> cases s <;> simp [time,keyProd] <;> omega

def scale (a : Key) (v : ℤ) : Row → Row
  | [] => []
  | (b,c) :: t => (keyProd a b, v*c) :: scale a v t

def comp (K : ℕ → Row) : Row → Row
  | [] => []
  | (a,v) :: t => scale a v (K a.i) ++ comp K t

lemma eval_append (w x : ℤ) (y : Signals) (t s : Row) :
    eval w y x (t ++ s) = eval w y x t + eval w y x s := by
  induction t with
  | nil => simp [eval]
  | cons a t ih =>
    obtain ⟨k,c⟩ := a
    simp [eval,ih,add_assoc]

lemma eval_scale (w x v : ℤ) (y : Signals) (a : Key) (t : Row) :
    eval w y x (scale a v t) = v * eval w y (time a w x) t := by
  induction t with
  | nil => simp [eval,scale]
  | cons b t ih =>
    obtain ⟨k,c⟩ := b
    simp only [scale,eval,ih,time_prod]
    change v*c*y k.i _ + _ = _
    ring

def applyRows (w : ℤ) (K : ℕ → Row) (y : Signals) : Signals :=
  fun j x => eval w y x (K j)

theorem eval_comp (w x : ℤ) (y : Signals) (K : ℕ → Row) (t : Row) :
    eval w (applyRows w K y) x t = eval w y x (comp K t) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨k,c⟩ := a
    simp only [eval,comp,eval_append,eval_scale,ih]
    rfl

def collect (k : Key) (c : ℤ) : Row → Row
  | [] => if c = 0 then [] else [(k,c)]
  | (b,v) :: t => if k = b then
      (if c+v = 0 then t else (k,c+v) :: t)
    else (b,v) :: collect k c t

def reduce : Row → Row
  | [] => []
  | (k,c) :: t => collect k c (reduce t)

lemma eval_collect (w x : ℤ) (y : Signals) (k : Key) (c : ℤ) (t : Row) :
    eval w y x (collect k c t) = c * y k.i (time k w x) + eval w y x t := by
  induction t with
  | nil =>
    by_cases h : c = 0 <;> simp [h,collect,eval]
  | cons b t ih =>
    obtain ⟨b,v⟩ := b
    by_cases h : k = b
    · subst b
      by_cases g : c+v = 0
      · have a : v = -c := by omega
        simp only [collect,if_true,if_pos g,eval]
        rw [a]
        ring
      · simp only [collect,if_true,if_neg g,eval]
        ring
    · simp only [collect,if_neg h,eval,ih]
      ring

theorem eval_reduce (w x : ℤ) (y : Signals) (t : Row) :
    eval w y x (reduce t) = eval w y x t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨k,c⟩ := a
    rw [reduce,eval_collect,ih,eval]

def mass : Row → ℤ
  | [] => 0
  | (_,c) :: t => |c| + mass t

def localRow : Row → Bool
  | [] => true
  | (k,_) :: t => decide (|k.d| ≤ 7) && localRow t

lemma size (w x B : ℤ) (y : Signals) (hy : ∀ i z, |y i z| ≤ B)
    (t : Row) : |eval w y x t| ≤ mass t * B := by
  induction t with
  | nil => simp [mass,eval]
  | cons a t ih =>
    obtain ⟨k,c⟩ := a
    rw [eval,mass,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy _ _) (abs_nonneg _)

def vanishes (w H : ℤ) (y : Signals) : Prop :=
  ∀ i z, z < H ∨ w-H < z → y i z = 0

lemma locality (w H x : ℤ) (y : Signals) (hy : vanishes w H y)
    (t : Row) (ht : localRow t = true) (hx : x < H-8 ∨ w-H+8 < x) :
    eval w y x t = 0 := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨k,c⟩ := a
    simp only [localRow,Bool.and_eq_true,decide_eq_true_eq,abs_le] at ht
    have h : y k.i (time k w x) = 0 := by
      apply hy
      unfold time
      split <;> omega
    rw [eval,h,ih ht.2,mul_zero,zero_add]

def diff (y : Signals) : Signals := fun i x => y i (x+1) - y i x

def prim (w : ℤ) (y : Signals) (x : ℤ) : Row → ℤ
  | [] => 0
  | (k,c) :: t =>
    c * (if k.rev then -y k.i (time k w x+1) else y k.i (time k w x)) + prim w y x t

lemma eval_diff (w x : ℤ) (y : Signals) (t : Row) :
    eval w (diff y) x t = prim w y (x+1) t - prim w y x t := by
  induction t with
  | nil => simp [eval,prim]
  | cons a t ih =>
    obtain ⟨k,c⟩ := a
    rw [eval,prim,prim,ih]
    unfold diff
    by_cases h : k.rev = true
    · have e : time k w (x+1) + 1 = time k w x := by simp [time,h]; omega
      simp only [h,if_true,e]
      ring
    · have e : time k w (x+1) = time k w x + 1 := by simp [time,h]; omega
      simp only [if_neg h,e]
      ring

lemma prim_local (w H x : ℤ) (y : Signals) (hy : vanishes w H y)
    (t : Row) (ht : localRow t = true) (hx : x < H-7 ∨ w-H+7 < x) :
    prim w y x t = 0 := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨k,c⟩ := a
    simp only [localRow,Bool.and_eq_true,decide_eq_true_eq,abs_le] at ht
    rw [prim,ih ht.2]
    split
    · rename_i hr
      have h : y k.i (time k w x+1) = 0 := by apply hy; rw [time,if_pos hr]; omega
      rw [h,neg_zero,mul_zero,zero_add]
    · rename_i hr
      have h : y k.i (time k w x) = 0 := by apply hy; rw [time,if_neg hr]; omega
      rw [h,mul_zero,zero_add]

end Balance.Delay
