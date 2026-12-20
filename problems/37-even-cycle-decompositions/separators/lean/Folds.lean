import Cuts

/-! Integer sums over explicit lists. All changes of variables are bijections. -/

namespace Quartic.Counting
open _root_.Quartic.System
open Classical
noncomputable section

variable {α β : Type}

def Z (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: t => f x + Z t f

theorem zeq (l : List α) {f g : α → Int} (h : ∀ a, f a = g a) : Z l f = Z l g :=
  congrArg (Z l) (funext h)

theorem zempty (l : List α) : Z l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x t ih => rw [Z, ih, Int.add_zero]

theorem zadd (l : List α) (f g : α → Int) :
    Z l (fun a => f a + g a) = Z l f + Z l g := by
  induction l with
  | nil => rfl
  | cons x t ih => rw [Z,Z,Z,ih]; omega

theorem zneg (l : List α) (f : α → Int) :
    Z l (fun a => - f a) = - Z l f := by
  induction l with
  | nil => rfl
  | cons x t ih => rw [Z,Z,ih]; omega

theorem zmul (l : List α) (c : Int) (f : α → Int) :
    Z l (fun a => c * f a) = c * Z l f := by
  induction l with
  | nil => exact (Int.mul_zero _).symm
  | cons x t ih => rw [Z,Z,ih,Int.mul_add]

theorem zright (l : List α) (c : Int) (f : α → Int) :
    Z l (fun a => f a * c) = Z l f * c := by
  induction l with
  | nil => exact (Int.zero_mul _).symm
  | cons x t ih => rw [Z,Z,ih,Int.add_mul]

theorem zswap (l : List α) (m : List β) (f : α → β → Int) :
    Z l (fun a => Z m (f a)) = Z m (fun b => Z l (fun a => f a b)) := by
  induction l with
  | nil => exact (zempty m).symm
  | cons x t ih =>
    rw [Z, ih, ← zadd]
    rfl

theorem zdvd (l : List α) (f : α → Int) {k : Int} (h : ∀ a, k ∣ f a) :
    k ∣ Z l f := by
  induction l with
  | nil => exact Int.dvd_zero _
  | cons x t ih => rw [Z]; exact Int.dvd_add (h x) ih

def ind (P : Prop) : Int := if P then 1 else 0

private theorem zAt' (x : α) (f : α → Int) (l : List α) (d : l.Nodup) :
    Z l (fun a => ind (a = x) * f a) = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp [Z]
  | cons y l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp d
    rw [Z,ih v]
    by_cases a : y = x
    · subst y; simp [ind,u]
    · simp [ind,a,Ne.symm a]

theorem zAt {l : List α} (L : Listing l) (x : α) (f : α → Int) :
    Z l (fun a => ind (a = x) * f a) = f x := by
  rw [zAt' x f l L.once, ite_eq_left (L.all _)]

theorem zOne {l : List α} (L : Listing l) (x : α) :
    Z l (fun a => ind (a = x)) = 1 := by
  simpa using zAt L x (fun _ => 1)

theorem zchange {l : List α} (L : Listing l) (p q : α → α)
    (qp : ∀ a, q (p a) = a) (pq : ∀ a, p (q a) = a) (f : α → Int) :
    Z l (fun a => f (p a)) = Z l f := by
  calc
    _ = Z l (fun a => Z l (fun b => ind (b = p a) * f b)) :=
      zeq l (fun a => (zAt L _ _).symm)
    _ = _ := by
      rw [zswap l l (fun a b => ind (b = p a) * f b)]
      apply zeq
      intro b
      have e : ∀ a, ind (b = p a) * f b = ind (a = q b) * f b := by
        intro a
        have e : b = p a ↔ a = q b := ⟨fun h => by rw [h,qp],fun h => by rw [h,pq]⟩
        simp only [e]
      exact (zeq l e).trans (zAt L _ (fun _ => f b))

theorem cancel {l : List α} (L : Listing l) (p : α → α) (pp : ∀ a, p (p a) = a)
    (f : α → Int) (h : ∀ a, f (p a) = - f a) : Z l f = 0 := by
  have e : Z l f = -Z l f :=
    (zchange L p p pp pp f).symm.trans ((zeq l h).trans (zneg l f))
  omega

end
end Quartic.Counting
