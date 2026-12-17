import Lean

/-!
An integer coefficient argument for the boundary-direction lemma.
The data specify the two orientations of each undirected cycle.
The contribution of the two cycles with prescribed opposite senses
is included in the fixed list of weights. The proof works for any
number of remaining cycles and any finite collection of such data.
-/
namespace HexDirection

abbrev Weights := List Int
abbrev Choices := List (Weights × Weights)

private theorem sum_append (x y : Weights) :
    (x ++ y).sum = x.sum + y.sum := by
  induction x with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append,List.sum_cons,ih,List.sum_cons]
    omega

private theorem sum_perm {x y : List Int} (h : x.Perm y) : x.sum = y.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Coefficient of degree k in the product of the linear factors 1+wT. -/
def coeff : Weights → Nat → Int
  | [], 0 => 1
  | [], _+1 => 0
  | _ :: l, 0 => coeff l 0
  | w :: l, k+1 => coeff l (k+1) + w * coeff l k

theorem coeff_zero (x : Weights) : coeff x 0 = 1 := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Alternating sum over all orientations of the cycles that are free. -/
def alt : Choices → Weights → Nat → Int
  | [], x, n => coeff x n
  | (a, b) :: l, x, n => alt l (x ++ a) n - alt l (x ++ b) n

theorem zero_cons (l : Choices) (x : Weights) (w : Int) :
    alt l (w :: x) 0 = alt l x 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨a,b⟩ := c
    simp only [alt, List.cons_append, ih]

theorem next_cons (l : Choices) (x : Weights) (w : Int) (n : Nat) :
    alt l (w :: x) (n+1) = alt l x (n+1) + w * alt l x n := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨a,b⟩ := c
    simp only [alt, List.cons_append, ih, Int.mul_sub]
    omega

def lead : Choices → Int
  | [] => 1
  | (a,b) :: l => (a.sum - b.sum) * lead l

/-- The first possible nonzero coefficient, together with the common
correction term one order higher. -/
theorem degrees (l : Choices) :
    (∀ n, n < l.length → ∀ x, alt l x n = 0) ∧
    (∀ x, alt l x l.length = lead l) ∧
    (∀ x, alt l x (l.length+1) =
      alt l [] (l.length+1) + x.sum * lead l) := by
  induction l with
  | nil =>
    refine ⟨by simp, coeff_zero, ?_⟩
    intro x
    induction x with
    | nil => simp
    | cons w x ih =>
      change coeff x 1 + w * coeff x 0 = coeff [] 1 + (w :: x).sum * lead []
      change coeff x 1 = coeff [] 1 + x.sum * lead [] at ih
      rw [ih, coeff_zero, List.sum_cons]
      simp [lead, coeff, Int.add_comm]
  | cons c l ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨low,eq,high⟩ := ih
    have lt : ∀ n, n < ((a,b)::l).length → ∀ x, alt ((a,b)::l) x n = 0 := by
      intro n h x
      rw [alt]
      simp only [List.length_cons] at h
      by_cases he : n = l.length
      · rw [he,eq,eq,Int.sub_self]
      · have hlt : n < l.length := by omega
        rw [low n hlt,low n hlt,Int.sub_self]
    have top : ∀ x, alt ((a,b)::l) x ((a,b)::l).length = lead ((a,b)::l) := by
      intro x
      rw [List.length_cons, alt, high (x ++ a), high (x ++ b), lead, sum_append,
        sum_append, Int.add_mul, Int.add_mul, Int.sub_mul]
      omega
    refine ⟨lt,top,?_⟩
    intro x
    induction x with
    | nil => simp
    | cons w x ih =>
      rw [next_cons,top,ih,List.sum_cons,Int.add_mul]
      omega

def oriented (l : Choices) : Prop :=
  ∀ c ∈ l, c.2.sum < c.1.sum

theorem lead_positive (l : Choices) (ok : oriented l) : 0 < lead l := by
  induction l with
  | nil => decide
  | cons c l ih =>
    obtain ⟨a,b⟩ := c
    have h : b.sum < a.sum := ok (a,b) (by simp)
    have t : oriented l := fun c hc => ok c (List.mem_cons_of_mem _ hc)
    rw [lead]
    exact Int.mul_pos (by omega) (ih t)

def sign (c : Nat) : Int := if (c/2)%2 = 0 then 1 else -1

structure Group where
  fixed : Weights
  free : Choices

def value (n : Nat) (g : Group) : Int :=
  sign g.free.length * alt g.free g.fixed n

def total (n : Nat) (gs : List Group) : Int :=
  (gs.map (value n)).sum

def Valid (g : Group) : Prop := oriented g.free

theorem sign_sq (n : Nat) (x : Int) : sign n * (sign n * x) = x := by
  unfold sign
  split <;> simp

theorem tail_sign (n : Nat) (gs : List Group)
    (ok : ∀ g ∈ gs, Valid g ∧ n ≤ g.free.length) :
    0 ≤ sign n * total n gs := by
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    have z := ih fun t ht => ok t (List.mem_cons_of_mem _ ht)
    obtain ⟨hg,h⟩ := ok g (by simp)
    have a : 0 ≤ sign n * value n g := by
      unfold value
      by_cases eq : n = g.free.length
      · rw [eq, sign_sq, (degrees g.free).2.1]
        exact Int.le_of_lt (lead_positive g.free hg)
      · rw [(degrees g.free).1 n (by omega)]
        simp
    change 0 ≤ sign n * (value n g + total n gs)
    rw [Int.mul_add]
    omega

theorem positive_at_shortest (g : Group) (gs : List Group) (hg : Valid g)
    (ok : ∀ h ∈ gs, Valid h ∧ g.free.length ≤ h.free.length) :
    0 < sign g.free.length * total g.free.length (g::gs) := by
  let n := g.free.length
  have p := tail_sign n gs ok
  have leadpos := lead_positive g.free hg
  have t : 0 < sign n * value n g := by
    unfold value
    change 0 < sign n * (sign n * alt g.free g.fixed g.free.length)
    rw [sign_sq, (degrees g.free).2.1]
    exact leadpos
  change 0 < sign n * (value n g + total n gs)
  rw [Int.mul_add]
  omega

/-- Each free crossing changes the sign at the chosen cycle, once. -/
def phase (clockwise counter : Nat) : Int :=
  if (((clockwise : Int) - counter) / 2) % 2 = 0 then 1 else -1

theorem phase_swap {a b c d : Nat}
    (h : ((a : Int) - b = (c : Int) - d + 2) ∨
       ((a : Int) - b = (c : Int) - d - 2)) :
    phase a b = -phase c d := by
  unfold phase
  split <;> split <;> omega

theorem phase_free (a b : Nat) :
    phase (a+1) (b+1) =
      sign (a+b) * (if b%2 = 0 then 1 else -1) := by
  unfold phase sign
  split <;> split <;> split <;> omega

private theorem cancel (x : List Int) (h : x.Perm (x.map fun a => -a)) :
    x.sum = 0 := by
  have r : (x.map fun a => -a).sum = -x.sum := by
    clear h
    induction x with
    | nil => simp
    | cons z zs ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  have e := sum_perm h
  omega

/-- The grouped coefficient cannot admit an involution with all signs
reversed. No bound on the number of terms or on the number of cycles. -/
theorem no_cancellation (g : Group) (gs : List Group) (hg : Valid g)
    (ok : ∀ h ∈ gs, Valid h ∧ g.free.length ≤ h.free.length) (x : List Int)
    (hx : x.sum = total g.free.length (g::gs)) :
    ¬ x.Perm (x.map fun a => -a) := by
  intro contra
  have hh := cancel x contra
  have hp := positive_at_shortest g gs hg ok
  rw [←hx,hh,Int.mul_zero] at hp
  omega


/-- Offset the sign so the two possible phases at the minimum agree. -/
def shifted (a : Int) (m : Nat) (excess : Int) : Int :=
  if ((excess - a - m) / 2) % 2 = 0 then 1 else -1

theorem shifted_flip (a : Int) (m : Nat) (x y : Int)
    (same : x = y+2 ∨ x = y-2) :
    shifted a m x = -shifted a m y := by
  unfold shifted
  split <;> split <;> omega

theorem shifted_parity (a d : Int) (m k j : Nat) :
    shifted a m (d+k-2*(j : Int)) =
      shifted a m (d+k) * (if j%2 = 0 then 1 else -1) := by
  unfold shifted
  split <;> split <;> split <;> omega

theorem shifted_min (a d : Int) (m : Nat) (h : a ≤ d ∧ d ≤ a+1) :
    shifted a m (d+m) = 1 := by
  unfold shifted
  split <;> omega

structure OrientedGroup where
  data : Group
  imbalance : Int

def adjusted (a : Int) (n : Nat) (g : OrientedGroup) :=
  shifted a n (g.imbalance+g.data.free.length) *
    alt g.data.free g.data.fixed n

def firstOrder (a : Int) (n : Nat) (g : OrientedGroup) : Prop :=
  Valid g.data ∧ n ≤ g.data.free.length ∧
  (g.data.free.length = n → a ≤ g.imbalance ∧ g.imbalance ≤ a+1)

theorem adjusted_positive (a : Int) (n : Nat) (g : OrientedGroup)
    (ok : firstOrder a n g) (eq : g.data.free.length = n) :
    0 < adjusted a n g := by
  obtain ⟨pos,_,reach⟩ := ok
  have hr := reach eq
  subst n
  rw [adjusted,shifted_min _ _ _ hr,Int.one_mul,(degrees g.data.free).2.1]
  exact lead_positive _ pos

theorem adjusted_sum (a : Int) (m : Nat) (l : List OrientedGroup)
    (ok : ∀ g ∈ l, firstOrder a m g) :
    0 ≤ (l.map (adjusted a m)).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    have t := ih fun y hy => ok y (List.mem_cons_of_mem _ hy)
    have p := ok g (by simp)
    have hh := p.2.1
    rw [List.map_cons,List.sum_cons]
    by_cases eq : g.data.free.length = m
    · have v := adjusted_positive a m g p eq
      omega
    · rw [adjusted,(degrees g.data.free).1 m (by omega),Int.mul_zero]
      omega

/-- Noncancellation with the imbalance restriction only on the shortest
groups. The ordered sign flip and grouping are handled separately. -/
theorem shifted_nonzero (a : Int) (m : Nat) (g : OrientedGroup)
    (l : List OrientedGroup) (ok : ∀ y ∈ g::l, firstOrder a m y)
    (eq : g.data.free.length = m) (x : List Int)
    (hx : x.sum = ((g::l).map (adjusted a m)).sum) :
    ¬ x.Perm (x.map fun z => -z) := by
  intro h
  have first := adjusted_positive a m g (ok g (by simp)) eq
  have tail := adjusted_sum a m l (fun y hy => ok y (List.mem_cons_of_mem _ hy))
  rw [List.map_cons,List.sum_cons] at hx
  have z := cancel x h
  omega

/-- Count distinct forced cycles of the two senses. For up to two marks,
or up to three using both senses, the total spread is at most one. -/
theorem spread (cw ccw u v : Nat)
    (n : cw+ccw ≤ 2 ∨ (cw+ccw ≤ 3 ∧ 0 < cw ∧ 0 < ccw))
    (p : u ≤ cw ∧ (0 < cw → 0 < u))
    (q : v ≤ ccw ∧ (0 < ccw → 0 < v)) :
    let a : Int := (if cw = 0 then 0 else 1) - (ccw : Int)
    a ≤ (u : Int)-v ∧ (u : Int)-v ≤ a+1 := by
  dsimp
  split <;> omega

#print axioms shifted_flip
#print axioms shifted_parity
#print axioms shifted_nonzero
#print axioms spread

#print axioms degrees
#print axioms positive_at_shortest
#print axioms phase_swap
#print axioms phase_free
#print axioms no_cancellation

end HexDirection
