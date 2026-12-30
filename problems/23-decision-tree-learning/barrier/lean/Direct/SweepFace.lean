import Direct.SweepGrid

/-! The common high and exterior low face has two disjoint prime endpoints. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

variable {F : Finset (Finset I)}

def face (f : Finset I → Prop) (P Q : Finset I) : Finset (Finset I) :=
  ((P \ Q) ∪ (Q \ P)).powerset.filter fun R => f ((P ∩ Q) ∪ R)

theorem on_face : R ∈ face f P Q ↔
    R ⊆ (P \ Q) ∪ (Q \ P) ∧ f ((P ∩ Q) ∪ R) := by
  simp only [face, mem_filter, mem_powerset]

theorem reduce_left (p : Prime f P) (Q : Finset I) : P \ Q ∈ face f P Q :=
  on_face.mpr ⟨subset_union_left, by rw [decomposition]; exact p.1⟩

theorem flip_face (f : Finset I → Prop) (P Q : Finset I) : face f P Q = face f Q P := by
  ext R
  rw [on_face, on_face, inter_comm P, union_comm (P \ Q)]

theorem whole (p : Prime f P) (a : R ∈ face f P Q) (l : R ⊆ P \ Q) : R = P \ Q := by
  have e := p.2 ((P ∩ Q) ∪ R)
    (union_subset inter_subset_left (l.trans sdiff_subset)) (on_face.mp a).2
  apply Subset.antisymm l
  intro i hi
  obtain ⟨ip,nq⟩ := mem_sdiff.mp hi
  rw [← e] at ip
  exact (mem_union.mp ip).resolve_left fun t => nq (mem_inter.mp t).2

theorem face_pos (p : Prime f P) (q : Prime f Q) (ne : P ≠ Q)
    (a : R ∈ face f P Q) : R.Nonempty := by
  by_contra e
  rw [not_nonempty_iff_eq_empty.mp e] at a
  have t : P ⊆ Q := by
    intro i y
    by_contra n
    have m : i ∈ P \ Q := mem_sdiff.mpr ⟨y,n⟩
    rw [← whole p a (empty_subset _)] at m
    simp at m
  exact ne (q.2 _ t p.1)

theorem disjoint_side (P Q : Finset I) : Disjoint (P \ Q) (Q \ P) :=
  disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1

theorem must_select {p q : ℕ} (sep : Disjoint U V)
    (sub : R ⊆ U ∪ V) (a : cost U V p q R ≤ cost U V p q U)
    (b : p * U.card < q) : R ⊆ U := by
  have e : (U ∩ V) = ∅ := disjoint_iff_inter_eq_empty.mp sep
  unfold cost at a
  rw [inter_self, e, card_empty, Nat.mul_zero] at a
  intro x hx
  rcases mem_union.mp (sub hx) with y|y
  · exact y
  · have z : 0 < (R ∩ V).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,y⟩⟩
    have := Nat.le_mul_of_pos_right q z
    omega

theorem endpoint_left (p : Prime f P) (Q : Finset I) :
    winner (face f P Q) (P \ Q) (Q \ P) (base (P \ Q)) (scale (P \ Q)) = P \ Q := by
  have t := reduce_left p Q
  have m := winner_ok ⟨_,t⟩ (P \ Q) (Q \ P) (base (P \ Q)) (scale (P \ Q))
  apply whole p m.1
  apply must_select (disjoint_side P Q) (on_face.mp m.1).1 (m.2.1 _ t)
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _)

theorem swapped {p q : ℕ} (a : cost U V p q R ≤ cost U V p q V) :
    cost V U q p R ≤ cost V U q p V := by
  unfold cost at *
  omega

theorem other_face (m : R ∈ face f P Q) : R ∈ face f Q P := by
  rw [flip_face]
  exact m

theorem endpoint_right (q : Prime f Q) (P : Finset I) :
    winner (face f P Q) (P \ Q) (Q \ P) (last (P \ Q) (Q \ P)) (scale (P \ Q)) =
    Q \ P := by
  have t := reduce_left q P
  rw [flip_face] at t
  have m := winner_ok ⟨_,t⟩ (P \ Q) (Q \ P) (last (P \ Q) (Q \ P)) (scale (P \ Q))
  have n := other_face m.1
  apply whole q n
  apply must_select (p := scale (P \ Q)) (q := last (P \ Q) (Q \ P))
    (disjoint_side Q P) (on_face.mp n).1
  · exact swapped (m.2.1 _ t)
  · exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (scale_large _))

end Direct.Sweep
