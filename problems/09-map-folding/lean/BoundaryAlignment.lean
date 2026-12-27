import OppositeArches
import EventOrder

/-! Alignment of the two visits to each slot of the doubled word.
The same argument excludes circular chains of matched markers. -/
namespace Morgan.Arches
open LineOrder

def rise (h : Nat → Int) (i j : Nat) (d : Int) :=
  (i < j → h j = h i + d) ∧ (j < i → h i = h j + d)

def drawn (P : Pred) (u v : Nat → Nat) : Chords := fun x y =>
  ∃ i, P i ∧ (x = u i ∧ y = v i ∨ x = v i ∧ y = u i)

theorem line_match {S P : Pred} {u v : Nat → Nat}
    (left : ∀ {i j}, P i → P j → u i = u j → i = j)
    (right : ∀ {i j}, P i → P j → v i = v j → i = j)
    (diff : ∀ {i j}, P i → P j → u i ≠ v j)
    (occ : ∀ x, S x ↔ ∃ i, P i ∧ (x = u i ∨ x = v i))
    (planar : ∀ {i j}, P i → P j → i ≠ j → Apart (u i) (v i) (u j) (v j)) :
    Matching S (drawn P u v) := by
  constructor
  · rintro x y ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (occ _).mpr ⟨i,hi,.inl rfl⟩
    · exact (occ _).mpr ⟨i,hi,.inr rfl⟩
  · intro x hx
    obtain ⟨i,hi,h|h⟩ := (occ x).mp hx
    · exact ⟨_,i,hi,.inl ⟨h,rfl⟩⟩
    · exact ⟨_,i,hi,.inr ⟨h,rfl⟩⟩
  · rintro x y ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨i,hi,.inr ⟨rfl,rfl⟩⟩
    · exact ⟨i,hi,.inl ⟨rfl,rfl⟩⟩
  · rintro x y ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact diff hi hi
    · exact (diff hi hi).symm
  · rintro x y z ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ ⟨j,hj,⟨h,rfl⟩|⟨h,rfl⟩⟩
    · exact congrArg v (left hi hj h)
    · exact False.elim (diff hi hj h)
    · exact False.elim (diff hj hi h.symm)
    · exact congrArg u (right hi hj h)
  · rintro x y z t ⟨i,hi,ha⟩ ⟨j,hj,hb⟩
    have p : Apart (u i) (v i) (u j) (v j) := by
      by_cases e : i = j
      · subst j
        unfold Apart inside
        omega
      exact planar hi hj e
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      unfold Apart inside at * <;> omega

theorem line_slope {P : Pred} {u v : Nat → Nat} {h : Nat → Int} {d : Int}
    (s : ∀ {i}, P i → rise h (u i) (v i) d) : Slope (drawn P u v) h d := by
  rintro x y ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (s hi).1
  · exact (s hi).2

structure Ribbon (P : Pred) (r : Edge) (u v : Nat → Nat) (h : Nat → Int) : Prop where
  upper : ∀ {i j}, P i → P j → u i = u j → i = j
  lower : ∀ {i j}, P i → P j → v i = v j → i = j
  disjoint : ∀ {i j}, P i → P j → u i ≠ v j
  mirror : ∀ {i j}, P i → P j → i ≠ j → Apart (u i) (v i) (u j) (v j)
  turns : ∀ {i}, P i → rise h (u i) (v i) (-1)
  cuts : ∀ {i j k l}, P i → P j → P k → P l → r i j → r k l → i ≠ k → j ≠ l →
    Apart (u i) (v j) (u k) (v l)
  height : ∀ {i j}, P i → P j → r i j → rise h (u i) (v j) 1

variable {P : Pred} {r : Edge} {u v : Nat → Nat} {h : Nat → Int}

theorem Ribbon.acyclic (w : Ribbon P r u v h) (xs : List Nat) (cov : ∀ i, P i → i ∈ xs)
    (L : Loop P r) : False := by
  let S x := ∃ i, L.sel i ∧ (x = u i ∨ x = v i)
  let b i := v (L.next i)
  have B : Matching S (drawn L.sel u v) :=
    line_match (fun t e => w.upper (L.sub t) (L.sub e))
      (fun t e => w.lower (L.sub t) (L.sub e))
      (fun t e => w.disjoint (L.sub t) (L.sub e))
      (fun _ => Iff.rfl) (fun t e => w.mirror (L.sub t) (L.sub e))
  have inj {i j} (a : L.sel i) (c : L.sel j) (e : L.next i = L.next j) : i = j :=
    (L.left a).symm.trans ((congrArg L.prev e).trans (L.left c))
  have A : Matching S (drawn L.sel u b) := by
    apply line_match
    · exact fun t e => w.upper (L.sub t) (L.sub e)
    · exact fun t e eq => inj t e (w.lower (L.sub (L.after t)) (L.sub (L.after e)) eq)
    · exact fun t e => w.disjoint (L.sub t) (L.sub (L.after e))
    · intro x
      constructor
      · rintro ⟨i,t,a|a⟩
        · exact ⟨i,t,.inl a⟩
        · refine ⟨L.prev i,L.before t,.inr ?_⟩
          unfold b
          rw [L.right t]
          exact a
      · rintro ⟨i,t,a|a⟩
        · exact ⟨i,t,.inl a⟩
        · exact ⟨_,L.after t,.inr a⟩
    · exact fun t e ne => w.cuts (L.sub t) (L.sub (L.after t)) (L.sub e)
        (L.sub (L.after e)) (L.link t) (L.link e) ne (fun eq => ne (inj t e eq))
  obtain ⟨i,hi⟩ := L.live
  refine incompatible (xs.map u ++ xs.map v) ?_ ⟨u i,i,hi,.inl rfl⟩ A B
    (line_slope (h := h) (fun t => w.height (L.sub t) (L.sub (L.after t)) (L.link t)))
    (line_slope (fun t => w.turns (L.sub t)))
  rintro x ⟨j,hj,rfl|rfl⟩
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,cov _ (L.sub hj),rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,cov _ (L.sub hj),rfl⟩))

theorem Ribbon.align (w : Ribbon P r u v h) (xs : List Nat)
    (cov : ∀ i, P i → i ∈ xs) : ∃ y, Strict P r y :=
  LineOrder.sort xs cov (w.acyclic xs cov)

#print axioms Ribbon.align
end Morgan.Arches
