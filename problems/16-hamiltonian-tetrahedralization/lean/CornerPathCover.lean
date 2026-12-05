import Std

/-! Restricting a disjoint path cover by deleting all the cells marked at a
given apex. Each nonempty path is an ordered list with a distinguished head.
The counting statements hold even for lists that repeat cells. -/
namespace CornerPathCover

def bit : Bool → Nat
  | true => 1
  | false => 0

/-- Count beginnings of maximal runs of a given color, starting with an
imaginary preceding color outside that run. -/
def starts (color prev : Bool) : List Bool → Nat
  | [] => 0
  | a :: t => (if a = color ∧ prev ≠ color then 1 else 0) + starts color a t

def lastColor (prev : Bool) : List Bool → Bool
  | [] => prev
  | a :: t => lastColor a t

private theorem balance (prev : Bool) (t : List Bool) :
    starts false prev t + bit (lastColor prev t) = starts true prev t + bit prev := by
  induction t generalizing prev with
  | nil => simp [starts, lastColor]
  | cons a t ih =>
    have h := ih a
    cases a <;> cases prev <;> simp [starts, lastColor, bit] at * <;> omega

/-- A path includes its first cell, even when the tail is empty. -/
abbrev Path (α : Type) := α × List α

def runs (mark : α → Bool) (c : Bool) (w : Path α) :=
  (if mark w.1 = c then 1 else 0) + starts c (mark w.1) (w.2.map mark)

def slots (mark : α → Bool) (w : Path α) :=
  bit (mark w.1) + bit (lastColor (mark w.1) (w.2.map mark))

theorem path_identity (mark : α → Bool) (w : Path α) :
    runs mark false w + slots mark w = 1 + runs mark true w := by
  have h := balance (mark w.1) (w.2.map mark)
  unfold runs slots
  cases e : mark w.1 <;> simp [e, bit] at * <;> omega

def total (f : α → Nat) (xs : List α) := (xs.map f).sum

theorem cover_identity (mark : α → Bool) (paths : List (Path α)) :
    total (runs mark false) paths + total (slots mark) paths =
      paths.length + total (runs mark true) paths := by
  induction paths with
  | nil => rfl
  | cons w ws ih =>
    have h := path_identity mark w
    simp [total] at *; omega

theorem sum_identity (mark : β → α → Bool) (paths : List (Path α)) (apices : List β) :
    total (fun v => total (runs (mark v) false) paths) apices +
    total (fun v => total (slots (mark v)) paths) apices =
      apices.length * paths.length + total (fun v => total (runs (mark v) true) paths) apices := by
  induction apices with
  | nil => simp [total]
  | cons v vs ih =>
    have h := cover_identity (mark v) paths
    simp [total, Nat.succ_mul] at *; omega

private theorem sum_pointwise (s : List β) (f g : β → Nat) :
    total (fun v => f v + g v) s = total f s + total g s := by
  induction s with
  | nil => rfl
  | cons v vs ih => simp [total] at *; omega

def follows (R : α → α → Prop) (a : α) : List α → Prop
  | [] => True
  | b :: t => R a b ∧ follows R b t

private theorem total_zero (s : List β) : total (fun _ => 0) s = 0 := by
  induction s with
  | nil => rfl
  | cons v vs ih => simpa [total] using ih

/-- A face has three corners and each transition to a face-adjacent triangle
introduces one new corner. Those two hypotheses compute all incidence runs. -/
theorem face_run_total (apices : List β) (mark : β → α → Bool)
    (x : α) (tail : List α)
    (three : ∀ a, total (fun v => if mark v a = true then 1 else 0) apices = 3)
    (step : follows (fun a b =>
      total (fun v => if mark v b = true ∧ mark v a ≠ true then 1 else 0) apices = 1) x tail) :
    total (fun v => runs (mark v) true (x,tail)) apices = 3 + tail.length := by
  have rest (a : α) (t : List α)
      (chain : follows (fun a b =>
        total (fun v => if mark v b = true ∧ mark v a ≠ true then 1 else 0) apices = 1) a t) :
      total (fun v => starts true (mark v a) (t.map (mark v))) apices = t.length := by
    induction t generalizing a with
    | nil => simp [starts, total_zero]
    | cons b t ih =>
      obtain ⟨hab, ht⟩ := chain
      simp only [List.map_cons, starts, sum_pointwise, hab, ih b ht, List.length_cons]
      omega
  simp only [runs, sum_pointwise, three, rest x tail step]

/-- Euler's count and the triangular incidence and endpoint counts enter as
explicit numerical hypotheses. -/
theorem deficit (mark : β → α → Bool) (paths : List (Path α)) (apices : List β)
    (hr : total (fun v => total (runs (mark v) true) paths) apices + 4 =
      2 * apices.length + 2 * paths.length)
    (he : total (fun v => total (slots (mark v)) paths) apices = 6 * paths.length) :
    total (fun v => total (runs (mark v) false) paths) apices + 4 * (paths.length + 1) =
      apices.length * (paths.length + 2) := by
  have h := sum_identity mark paths apices
  rw [he] at h
  simp only [Nat.mul_add]
  omega

private theorem lower (xs : List Nat) (f gap : Nat) (hf : ∀ x ∈ xs, f ≤ x) :
    xs.length * (f + gap) ≤ xs.sum + (xs.filter (· < f + gap)).length * gap := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha := hf a (by simp)
    have ht := ih (fun x hx => hf x (by simp [hx]))
    by_cases hh : a < f + gap <;> simp [hh, Nat.succ_mul] <;> omega

theorem four_apices (counts : List Nat) (p : Nat)
    (nonempty : ∀ c ∈ counts, 1 ≤ c)
    (h : counts.sum + 4 * (p+1) = counts.length * (p+2)) :
    4 ≤ (counts.filter (· < p+2)).length := by
  have l := lower counts 1 (p+1) nonempty
  have e : 1+(p+1) = p+2 := by omega
  rw [e] at l
  exact Nat.le_of_mul_le_mul_right (show 4*(p+1) ≤ _ from by omega) (by omega)

theorem eight_apices (counts : List Nat)
    (two : ∀ c ∈ counts, 2 ≤ c)
    (h : counts.sum + 8 = counts.length * 3) :
    8 ≤ (counts.filter (· < 3)).length := by
  have l := lower counts 2 1 two
  simp only [Nat.mul_one, show 2 + 1 = 3 from rfl] at l
  omega

#print axioms path_identity
#print axioms cover_identity
#print axioms face_run_total
#print axioms deficit
#print axioms four_apices
#print axioms eight_apices
end CornerPathCover
