import Std

/- Each open path transports a vector of bits. Coordinate j has odd
boundary at the distinguished terminal root and at j, unless j = root.
No injectivity of the path endpoints is assumed. -/
namespace Routing.Port

variable {A : Type} [DecidableEq A]

structure Link (A : Type) where
  start : A
  stop : A
  label : A → Bool

def incidence (e : Link A) (x : A) :=
  decide (e.start = x) ^^ decide (e.stop = x)

def net (j : A) (x : A) : List (Link A) → Bool
  | [] => false
  | e::E => (e.label j && incidence e x) ^^ net j x E

def dot (f g : A → Bool) : List A → Bool
  | [] => false
  | x::L => (f x && g x) ^^ dot f g L

omit [DecidableEq A] in
theorem dotAdd (f g h : A → Bool) (L : List A) :
    dot f (fun x => g x ^^ h x) L = (dot f g L ^^ dot f h L) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [dot,dot,dot,ih]
    exact (show ∀ a b c p q : Bool,
      ((a && (b ^^ c)) ^^ (p ^^ q)) = (((a && b) ^^ p) ^^ ((a && c) ^^ q))
        by decide) _ _ _ _ _

theorem dotSpike (f : A → Bool) (L : List A) (ok : L.Nodup) (r : A) :
    dot f (fun x => decide (r=x)) L = if r ∈ L then f r else false := by
  induction L with
  | nil => simp [dot]
  | cons a L ih =>
    have h := List.nodup_cons.mp ok
    rw [dot,ih h.2]
    by_cases e : r=a
    · subst r
      simp [h.1]
    · simp [e]

theorem constantEdge (f : A → Bool) (L : List A) (ok : L.Nodup)
    (all : ∀ x, x ∈ L) (e : Link A) (he : f e.start = f e.stop) (j : A) :
    dot f (fun x => e.label j && incidence e x) L = false := by
  cases e.label j with
  | false =>
    have z (S : List A) : dot f (fun _ => false) S = false := by
      induction S with
      | nil => rfl
      | cons a S ih => simp [dot,ih]
    exact z L
  | true =>
    simp only [Bool.true_and,incidence]
    rw [dotAdd, dotSpike f L ok, dotSpike f L ok]
    simp [all, he]

theorem sumLinks (f : A → Bool) (L : List A) (ok : L.Nodup) (all : ∀ x, x ∈ L)
    (E : List (Link A)) (joins : ∀ e ∈ E, f e.start=f e.stop) (j : A) :
    dot f (fun x => net j x E) L = false := by
  induction E with
  | nil =>
    have z (S : List A) : dot f (fun _ => false) S = false := by
      induction S with
      | nil => rfl
      | cons a S ih => simp [dot,ih]
    exact z L
  | cons e E ih =>
    simp only [net]
    rw [dotAdd, constantEdge f L ok all e (joins e (by simp)) j]
    simpa only [Bool.false_xor] using ih (fun a h => joins a (List.mem_cons_of_mem _ h))

theorem singleOrder (root : A) (L : List A) (ok : L.Nodup) (all : ∀ x, x ∈ L)
    (E : List (Link A)) (conservation : ∀ j x, net j x E =
       (decide (root=x) ^^ decide (j=x)))
    (f : A → Bool) (joins : ∀ e ∈ E, f e.start = f e.stop) (j : A) : f root = f j := by
  have t := sumLinks f L ok all E joins j
  simp only [conservation] at t
  rw [dotAdd,dotSpike f L ok,dotSpike f L ok] at t
  simpa [all] using t

end Routing.Port
