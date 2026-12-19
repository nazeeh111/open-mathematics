import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
The local coefficient system in the surface completion theorem.
A strip lists the singly supported cells on one of the two boundary
links at a missing edge. Strips with the same hub intersect along the
edges of a connected graph. The geometry that gives these lists, the
integer right-hand sides and the zero at each hub are treated in the
paper.
-/
namespace BoundaryCompletion
variable {V S D : Type}

inductive Walk {α : Type} (e : α → α → Prop) (v : α) : α → Prop
  | nil : Walk e v v
  | snoc {u w} : Walk e v u → e u w → Walk e v w

inductive Consecutive {α : Type} (u v : α) : List α → Prop
  | head (xs) : Consecutive u v (u :: v :: xs)
  | tail {xs} (a) : Consecutive u v xs → Consecutive u v (a :: xs)

structure Network (V S D : Type) where
  hub : S → V
  link : V → V → List S
  isAxis : V → V → Prop
  adj : V → V → Prop
  base : V → S
  atBase : ∀ p, hub (base p) = p
  cover : ∀ s, ∃ q, isAxis (hub s) q ∧ s ∈ link (hub s) q
  intersect : ∀ p q r, isAxis p q → isAxis p r → adj q r →
    ∃ s, s ∈ link p q ∧ s ∈ link p r
  conn : ∀ p q r, isAxis p q → isAxis p r →
    Walk (fun i j => isAxis p i ∧ isAxis p j ∧ adj i j) q r
  left : D → S
  right : D → S

def Network.Edge (N : Network V S D) (s t : S) : Prop :=
  ∃ p q, N.isAxis p q ∧ Consecutive s t (N.link p q)

private theorem fromHead {R : S → S → Prop}
    (refl : ∀ a, R a a) (trans : ∀ a b c, R a b → R b c → R a c)
    (u : S) (xs : List S)
    (step : ∀ a b, Consecutive a b (u :: xs) → R a b) :
    ∀ s ∈ u :: xs, R u s := by
  induction xs generalizing u with
  | nil =>
    intro s hs
    rw [List.mem_singleton.mp hs]
    exact refl u
  | cons v xs ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact refl _
    · exact trans u v s (step u v (.head xs))
        (ih v (fun a b h => step a b (.tail u h)) s hs)

variable (N : Network V S D)

theorem propagate (R : S → S → Prop)
    (refl : ∀ a, R a a) (symm : ∀ a b, R a b → R b a)
    (trans : ∀ a b c, R a b → R b c → R a c)
    (step : ∀ s t, N.Edge s t → R s t)
    (s t : S) (same : N.hub s = N.hub t) : R s t := by
  have strip (p q : V) (h : N.isAxis p q) :
      ∀ a ∈ N.link p q, ∀ b ∈ N.link p q, R a b := by
    cases e : N.link p q with
    | nil => simp
    | cons v xs =>
      have seq : ∀ a b, Consecutive a b (v :: xs) → R a b := by
        intro a b w
        exact step a b ⟨p, q, h, by rw [e]; exact w⟩
      intro a ha b hb
      have cw := fromHead refl trans v xs seq
      exact trans a v b (symm _ _ (cw a ha)) (cw b hb)
  obtain ⟨q, hq, hs⟩ := N.cover s
  obtain ⟨r, hr, ht⟩ := N.cover t
  rw [← same] at hr ht
  have path := N.conn (N.hub s) q r hq hr
  suffices h : ∀ z ∈ N.link (N.hub s) r, R s z from h t ht
  clear ht hr
  induction path with
  | nil => exact strip _ _ hq s hs
  | @snoc a b _ e ih =>
    obtain ⟨u, ha, hb⟩ := N.intersect _ a b e.1 e.2.1 e.2.2
    intro v hv
    exact trans _ _ _ (ih u ha) (strip _ _ e.2.1 _ hb _ hv)

structure Solution (N : Network V S D) (b : S → S → ℤ) (c : D → ℤ) where
  x : S → ℝ
  y : D → ℝ
  edge : ∀ s t, N.Edge s t → x s - x t = b s t
  split : ∀ d, y d = x (N.left d) + x (N.right d) + c d

variable {N} {b : S → S → ℤ} {c : D → ℤ}
variable (u v : Solution N b c)

def Normalized : Prop :=
  (∀ s, 0 ≤ u.x s) ∧ (∀ p, ∃ s, N.hub s = p ∧ u.x s = 0)

theorem kernel :
    ∃ z : V → ℝ, (∀ s, u.x s - v.x s = z (N.hub s)) ∧
      ∀ d, u.y d - v.y d = z (N.hub (N.left d)) + z (N.hub (N.right d)) := by
  let z := fun p => u.x (N.base p) - v.x (N.base p)
  have a (s : S) : u.x s - v.x s = z (N.hub s) := by
    apply propagate N (fun i j => u.x i - v.x i = u.x j - v.x j)
      (fun _ => rfl) (fun _ _ e => e.symm) (fun _ _ _ e f => e.trans f)
      _ s (N.base (N.hub s)) (N.atBase _).symm
    intro i j e
    linarith only [u.edge i j e, v.edge i j e]
  refine ⟨z, a, ?_⟩
  intro d
  rw [u.split, v.split, ← a, ← a]
  linarith

theorem unique_normalized (hu : Normalized u) (hv : Normalized v) :
    u.x = v.x ∧ u.y = v.y := by
  obtain ⟨z, hx, hy⟩ := kernel u v
  have hz (p : V) : z p = 0 := by
    obtain ⟨s, hs, he⟩ := hu.2 p
    obtain ⟨t, ht, hf⟩ := hv.2 p
    have a := hx s
    have d := hx t
    rw [hs] at a
    rw [ht] at d
    linarith only [a, d, he, hf, hv.1 s, hu.1 t]
  constructor
  · funext s
    exact sub_eq_zero.mp ((hx s).trans (hz _))
  · funext d
    apply sub_eq_zero.mp
    rw [hy d, hz, hz, add_zero]

theorem integral_normalized (hu : Normalized u) :
    (∀ s, ∃ k : ℤ, u.x s = k) ∧ (∀ d, ∃ k : ℤ, u.y d = k) := by
  let R := fun i j => ∃ k : ℤ, u.x i - u.x j = k
  have h (i j : S) (he : N.hub i = N.hub j) : R i j := by
    apply propagate N R _ _ _ _ i j he
    · exact fun a => ⟨0, by simp⟩
    · rintro a b' ⟨k, hk⟩
      exact ⟨-k, by rw [Int.cast_neg]; linarith only [hk]⟩
    · rintro a b' c' ⟨k, hk⟩ ⟨l, hl⟩
      exact ⟨k+l, by rw [Int.cast_add]; linarith only [hk, hl]⟩
    · exact fun a b' h' => ⟨b a b', u.edge _ _ h'⟩
  have single (s : S) : ∃ k : ℤ, u.x s = k := by
    obtain ⟨t, ht, h0⟩ := hu.2 (N.hub s)
    obtain ⟨k, hk⟩ := h _ _ ht.symm
    exact ⟨k, by simpa [h0] using hk⟩
  refine ⟨single, ?_⟩
  intro d
  obtain ⟨i, hi⟩ := single (N.left d)
  obtain ⟨j, hj⟩ := single (N.right d)
  exact ⟨i+j+c d, by rw [u.split, hi, hj, Int.cast_add, Int.cast_add]⟩

#print axioms propagate
#print axioms kernel
#print axioms unique_normalized
#print axioms integral_normalized
end BoundaryCompletion
