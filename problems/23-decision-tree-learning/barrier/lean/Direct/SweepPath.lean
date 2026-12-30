import Direct.SweepBridge
import Direct.SweepBlocks

/-! Sweeping all integer prices gives a dense block or an interval path. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

def blocks (f : Finset I → Prop) (P Q : Finset I) :=
  offer (face f P Q) (P \ Q) (Q \ P)

def point (f : Finset I → Prop) (P Q : Finset I) (p : ℕ) :=
  winner (face f P Q) (P \ Q) (Q \ P) p (scale (P \ Q))

def shade (f : Finset I → Prop) (P Q C : Finset I) (p : ℕ) :=
  position P Q C (point f P Q p)

theorem small (p : Prime f P) (Q : Finset I) (t : ℕ) :
    (layer (blocks f P Q) t).card ≤ 2 :=
  two_per_size ⟨_,reduce_left p Q⟩ _ _ t

theorem at_left (p : Prime f P) (C Q : Finset I) :
    shade f P Q C (base (P \ Q)) = P ∩ C := by
  unfold shade position point
  rw [endpoint_left p, decomposition]

theorem at_right (q : Prime f Q) (C P : Finset I) :
    shade f P Q C (last (P \ Q) (Q \ P)) = Q ∩ C := by
  unfold shade position point
  rw [endpoint_right q, inter_comm P Q, decomposition]

theorem start_mixed (p : Prime f P) (q : Prime f Q) (ne : P ≠ Q)
    (no : ¬∃ B ∈ blocks f P Q, Dense C B) : ¬P ⊆ C := by
  let U := P \ Q
  let V := Q \ P
  have h := visited (face f P Q) V (U := U) (le_refl (base U)) (order U V)
  change point f P Q (base U) ∈ route (face f P Q) U V at h
  have e : point f P Q (base U) = U := endpoint_left p Q
  rw [e] at h
  have light : ¬Dense C (U ∩ U) := (both_light no h).1
  rw [inter_self] at light
  intro sub
  apply light
  refine ⟨face_pos p q ne (reduce_left p Q), ?_⟩
  have a : U ⊆ C := sdiff_subset.trans sub
  rw [inter_eq_left.mpr a]
  omega

theorem next_live (inc : Monotone f) (p : Prime f P) (q : Prime f Q)
    (ne : P ≠ Q) (no : ¬∃ B ∈ blocks f P Q, Dense C B)
    {i : ℕ} (l : base (P \ Q) ≤ i) (r : i < last (P \ Q) (Q \ P)) :
    Neighbor f C (shade f P Q C i) (shade f P Q C (i+1)) := by
  let U := P \ Q
  let V := Q \ P
  have ex : (face f P Q).Nonempty := ⟨_,reduce_left p Q⟩
  have a := winner_ok ex U V i (scale U)
  have b := winner_ok ex U V (i+1) (scale U)
  have x := both_light (C := C) (F := face f P Q) (U := U) (V := V) no
    (visited (face f P Q) V l r.le)
  have y := both_light (C := C) (F := face f P Q) (U := U) (V := V) no
    (visited (face f P Q) V (Nat.le_succ_of_le l) r)
  apply share inc a.1 b.1
  intro m
  have lt := cheaper (C := C) (U := U) (V := V) (p := i) l (scale_large U)
    (on_face.mp a.1).1 (face_pos p q ne a.1) x.1 x.2
    (on_face.mp b.1).1 (face_pos p q ne b.1) y.1 y.2 (b.2.1 _ a.1)
  exact (not_lt_of_ge (a.2.1 _ m)) lt

theorem sweep (inc : Monotone f) (p : Prime f P) (q : Prime f Q) (ne : P ≠ Q) :
    (∃ B ∈ blocks f P Q, Dense C B) ∨ Related f C (P ∩ C) (Q ∩ C) := by
  by_cases yes : ∃ B ∈ blocks f P Q, Dense C B
  · exact .inl yes
  apply Or.inr
  have all : ∀ i, base (P \ Q) ≤ i → i ≤ last (P \ Q) (Q \ P) →
      Path f C ((P ∩ C) ∩ (Q ∩ C)) ((P ∩ C) ∪ (Q ∩ C)) (P ∩ C) (shade f P Q C i) := by
    intro i low
    induction i, low using Nat.le_induction with
    | base =>
      intro _
      rw [at_left p]
      exact .start inter_subset_left subset_union_left (prime_live inc p (start_mixed p q ne yes))
    | succ i hi ih =>
      intro high
      have z := winner_ok (F := face f P Q) ⟨_,reduce_left p Q⟩
        (P \ Q) (Q \ P) (i+1) (scale (P \ Q))
      exact .step (ih (Nat.le_of_succ_le high)) (between C z.1).1 (between C z.1).2
        (next_live inc p q ne yes hi high)
  have e := all _ (order (P \ Q) (Q \ P)) le_rfl
  rw [at_right q] at e
  exact e

end Direct.Sweep
