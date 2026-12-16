import Templates

/-! Compress all words of one free length into a single coefficient.
The test function is arbitrary, so one proof counts every layer, computes
its contribution to a recurrence, and controls the largest free length. -/
namespace Seven.Template
set_option maxHeartbeats 1800000

abbrev Histogram := List Nat

def count (s : Rows) (f : Nat → Nat) := (s.map fun u => f (free u)).sum

def pay (k : Nat) : Histogram → (Nat → Nat) → Nat
  | [], _ => 0
  | m :: s, f => m * f 0 + pay k s (fun x => f (k+x))

def describes (k : Nat) (s : Rows) (v : Histogram) :=
  ∀ f, count s f = pay k v f

def plus : Histogram → Histogram → Histogram
  | [], t => t
  | s, [] => s
  | a::s, b::t => (a+b) :: plus s t

def scale (m : Nat) (s : Histogram) := s.map (m * ·)

def shift : Histogram → Histogram
  | [] => []
  | h::t => 0::h::t

def conv : Histogram → Histogram → Histogram
  | [], _ => []
  | a::s, t => plus (scale a t) (shift (conv s t))

theorem pay_plus (k : Nat) (s t : Histogram) (f : Nat → Nat) :
    pay k (plus s t) f = pay k s f + pay k t f := by
  induction s generalizing t f with
  | nil => simp [pay,plus]
  | cons a s ih =>
    cases t with
    | nil => simp [pay,plus]
    | cons b t =>
      rw [plus,pay,pay,pay,ih,Nat.add_mul]
      omega

theorem pay_scale (k m : Nat) (s : Histogram) (f : Nat → Nat) :
    pay k (scale m s) f = m * pay k s f := by
  induction s generalizing f with
  | nil => simp [pay,scale]
  | cons a s ih =>
    change m*a*f 0 + pay k (scale m s) (fun x => f (k+x)) = m*pay k (a::s) f
    rw [ih,pay,Nat.mul_add,Nat.mul_assoc]

theorem pay_shift (k : Nat) (s : Histogram) (f : Nat → Nat) :
    pay k (shift s) f = pay k s (fun x => f (k+x)) := by
  cases s <;> simp [pay,shift]

theorem pay_conv (k : Nat) (s t : Histogram) (f : Nat → Nat) :
    pay k (conv s t) f = pay k s (fun x => pay k t (fun y => f (x+y))) := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    rw [conv,pay_plus,pay_scale,pay_shift,ih]
    simp only [pay,Nat.zero_add,Nat.add_assoc]

theorem count_pairs (s t : Rows) (f : Nat → Nat) :
    count (pairs s t) f = count s (fun x => count t (fun y => f (x+y))) := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    have e : count (t.map (u ++ ·)) f = count t (fun y => f (free u+y)) := by
      simp [count,List.map_map,Function.comp_def,free_append]
    change count (t.map (u ++ ·) ++ pairs s t) f =
      count t (fun y => f (free u+y)) + count s (fun x => count t (fun y => f (x+y)))
    rw [← ih,← e]
    simp only [count,List.map_append,List.sum_append]

variable {k m d : Nat} {s t : Rows} {v w : Histogram}

theorem describe_join (hs : describes k s v) (ht : describes k t w) :
    describes k (s++t) (plus v w) := by
  intro f
  rw [pay_plus,← hs,← ht]
  simp only [count,List.map_append,List.sum_append]

theorem describe_product (hs : describes k s v) (ht : describes k t w) :
    describes k (pairs s t) (conv v w) := by
  intro f
  rw [pay_conv,count_pairs,hs]
  congr 1
  funext x
  exact ht _

theorem describe_plain {x : Book} (h : x.length = m) :
    describes k (plain x) [m] := by
  subst m
  intro f
  induction x with
  | nil => simp [count,plain,pay]
  | cons u x ih =>
    change f (free (u.map some)) + count (plain x) f = _
    rw [plain_free,ih]
    simp only [pay,List.length_cons,Nat.succ_mul]
    omega

theorem describe_blanks (k m : Nat) :
    describes k (blanks (k*m)) (List.replicate m 0 ++ [1]) := by
  intro f
  have e : ∀ (n : Nat) (g : Nat → Nat),
      pay k (List.replicate n 0 ++ [1]) g = g (k*n) := by
    intro n
    induction n with
    | zero => intro g; simp [pay]
    | succ n ih =>
      intro g
      rw [List.replicate_succ,List.cons_append,pay,Nat.zero_mul,Nat.zero_add,ih,Nat.mul_succ,
          Nat.add_comm k (k*n)]
  rw [e]
  simp [count,blanks,blanks_free]

theorem eval (hs : good d s) (h : describes k s v) (a b : Nat) :
    score a b s = pay k v (fun i => a^i*b^(d-i)) := by
  rw [← h]
  unfold score count
  congr 1
  apply List.map_congr_left
  intro u hu
  simp only [price,hs.1 u hu]

theorem short_of_pay (h : describes k s v)
    (e : pay k v (fun i => if i < d then 0 else 1) = 0) :
    ∀ u ∈ s, free u < d := by
  rw [← h] at e
  suffices r : ∀ t : Rows, count t (fun i => if i < d then 0 else 1) = 0 →
      ∀ u ∈ t, free u < d from r _ e
  intro t
  induction t with
  | nil => simp
  | cons x t ih =>
    intro ht u hu
    change (if free x < d then 0 else 1) + count t (fun i => if i < d then 0 else 1) = 0 at ht
    rcases List.mem_cons.mp hu with h'|h'
    · subst u; split at ht <;> omega
    · exact ih (by omega) _ h'

end Seven.Template
