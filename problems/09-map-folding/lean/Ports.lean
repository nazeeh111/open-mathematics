import Std

/-!
Why the two ends of a collection of passes recover the two pages of the
stamp path. This argument is independent of the lengths of the paths and
requires no registration at the outer guards.
-/

namespace ThreeRows.Ports

abbrev Edge := Nat × Nat

def parity (f : Nat → Bool) : List Nat → Bool
  | [] => false
  | a :: s => f a ^^ parity f s

private theorem swap3 (x y z : Bool) : (x ^^ (y ^^ z)) = (y ^^ (x ^^ z)) := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem shuffle (x y z w : Bool) :
    ((x ^^ y) ^^ (z ^^ w)) = ((x ^^ z) ^^ (y ^^ w)) := by
  rw [Bool.xor_assoc, Bool.xor_assoc x z, swap3 y]

private theorem parity_perm (f : Nat → Bool) {s t} (h : List.Perm s t) :
    parity f s = parity f t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [parity, ih]
  | swap _ _ _ => exact swap3 _ _ _
  | trans _ _ ih jh => exact ih.trans jh

private theorem parity_append (f : Nat → Bool) (s t) :
    parity f (s ++ t) = (parity f s ^^ parity f t) := by
  induction s with
  | nil => simp [parity]
  | cons _ _ ih => simp [parity, ih, Bool.xor_assoc]

/-- Parity of the number of ordered pairs in increasing order. -/
def mix (s t : List Nat) := parity (fun x => parity (fun y => decide (x < y)) t) s

private theorem mix_perm {s s' t t'} (hs : List.Perm s s') (ht : List.Perm t t') :
    mix s t = mix s' t' := by
  unfold mix
  rw [parity_perm _ hs]
  exact congrArg (fun f => parity f s') (funext fun _ => parity_perm _ ht)

private theorem mix_left (s t u) :
    mix (s ++ t) u = (mix s u ^^ mix t u) := parity_append _ _ _

private theorem mix_right (s t u) :
    mix s (t ++ u) = (mix s t ^^ mix s u) := by
  induction s with
  | nil => simp [mix, parity]
  | cons x s ih =>
    unfold mix at *
    simp only [parity, ih]
    rw [parity_append]
    exact shuffle _ _ _ _

def ends : List Edge → List Nat
  | [] => []
  | (x,y) :: es => x :: y :: ends es

/-- On distinct ranks, equivalent to nonalternation. -/
def EvenPair (e f : Edge) := mix [e.1,e.2] [f.1,f.2] = false

theorem even_iff {a b c d : Nat} (ab : a < b) (cd : c < d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    EvenPair (a,b) (c,d) ↔ ¬ (a < c ∧ c < b ∧ b < d) ∧ ¬ (c < a ∧ a < d ∧ d < b) := by
  by_cases x : a < c <;> by_cases y : a < d <;> by_cases z : b < c <;>
    by_cases w : b < d <;> simp [EvenPair, mix, parity, x, y, z, w] <;> omega

private theorem one_edge {e : Edge} {t : List Edge} (h : ∀ f ∈ t, EvenPair e f) :
    mix [e.1,e.2] (ends t) = false := by
  induction t with
  | nil => simp [ends, mix, parity]
  | cons f t ih =>
    change mix [e.1,e.2] ([f.1,f.2] ++ ends t) = false
    rw [mix_right, show mix [e.1,e.2] [f.1,f.2] = false from h f (by simp),
      ih (fun g hg => h g (by simp [hg]))]
    rfl

theorem same_page {s t : List Edge} (h : ∀ e ∈ s, ∀ f ∈ t, EvenPair e f) :
    mix (ends s) (ends t) = false := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    change mix ([e.1,e.2] ++ ends s) (ends t) = false
    rw [mix_left, one_edge (h e (by simp)), ih (fun f hf => h f (by simp [hf]))]
    rfl

/-- A central edge and any number of successive two-edge extensions.
The first edge list is the page incident to the two ports. -/
inductive Path : Nat → Nat → List Edge → List Edge → List Nat → Prop
  | join (a b : Nat) : Path a b [(a,b)] [] []
  | extend {x y s t i} (a b : Nat) :
      Path x y s t i → Path a b ((a,x) :: (b,y) :: t) s (x :: y :: i)

theorem Path.incidence {a b s t i} (p : Path a b s t i) :
    (ends s).Perm ([a,b] ++ i) ∧ (ends t).Perm i := by
  induction p with
  | join => exact ⟨.refl _, .refl _⟩
  | @extend x y s t i a b _ ih =>
    exact ⟨.cons a ((List.Perm.swap b x (y :: ends t)).trans
        (.cons b (.cons x (.cons y ih.2)))), ih.1⟩

private theorem parity_congr {f g : Nat → Bool} {s : List Nat}
    (h : ∀ x ∈ s, f x = g x) : parity f s = parity g s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [parity, parity, h x (by simp), ih (by
      intro y hy
      exact h y (by simp [hy]))]

private theorem first_two {a b : Nat} {s : List Nat}
    (h : ∀ y ∈ s, a < y ↔ b < y) : mix [a,b] s = false := by
  have e : parity (fun y => decide (a < y)) s = parity (fun y => decide (b < y)) s :=
    parity_congr (fun y hy => by simp [h y hy])
  simp [mix, parity, e]

private theorem last_two {a b : Nat} {s : List Nat}
    (h : ∀ x ∈ s, x < a ↔ x < b) : mix s [a,b] = false := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hh := ih (fun y hy => h y (by simp [hy]))
    simp [mix, parity] at hh ⊢
    simp [h x (by simp), hh]

/-- Any length. Separation only has to hold between one path's internal
ranks and the other path's two ports. -/
theorem path_ports {a b c d s t u v i j}
    (p : Path a b s t i) (q : Path c d u v j)
    (first : ∀ e ∈ s, ∀ f ∈ u, EvenPair e f)
    (second : ∀ e ∈ t, ∀ f ∈ v, EvenPair e f)
    (left : ∀ y ∈ j, a < y ↔ b < y)
    (right : ∀ x ∈ i, x < c ↔ x < d) :
    EvenPair (a,b) (c,d) := by
  have h := same_page first
  have k := same_page second
  rw [mix_perm p.incidence.2 q.incidence.2] at k
  rw [mix_perm p.incidence.1 q.incidence.1, mix_left, mix_right, mix_right,
      first_two left, last_two right, k] at h
  simpa [EvenPair] using h

end ThreeRows.Ports
