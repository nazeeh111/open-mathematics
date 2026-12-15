import Direct.Batch

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Batch
open Slots Pivots Graphs

set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 6500

variable {m h b d : ℕ} {J : Type}

def charge (P : Finset (Wire m h b d J)) : Finset (Owner m) :=
  if (touched P).card < (m+m)*m then
    univ.filter (fun i => ¬ clean P i)
  else univ

theorem charge_size (pos : 0 < m) (P : Finset (Wire m h b d J)) :
    (charge P).card ≤ P.card := by
  unfold charge
  split
  · let f : Wire m h b d J → Owner m
      | .inr (.inr (.inl (u,_))) => u
      | _ => (⟨0,by omega⟩, ⟨0,pos⟩)
    apply le_trans _ (card_image_le (f := f) (s := P))
    apply card_le_card
    intro u hu
    have bad := (mem_filter.mp hu).2
    unfold clean at bad
    push_neg at bad
    obtain ⟨j,hj⟩ := bad
    exact mem_image.mpr ⟨req u j,hj,rfl⟩
  · rename_i high
    let f : Wire m h b d J → Pos m
      | .inl (i,_) => i
      | .inr (.inl (i,_)) => i
      | _ => (⟨0,by omega⟩,⟨0,by omega⟩)
    have sub : touched P ⊆ P.image f := by
      intro i hi
      rcases (mem_filter.mp hi).2 with ⟨j,hj⟩ | ⟨j,hj⟩
      · exact mem_image.mpr ⟨sig i j,hj,rfl⟩
      exact mem_image.mpr ⟨out i j,hj,rfl⟩
    rw [card_univ, Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.le_of_not_gt high).trans ((card_le_card sub).trans card_image_le)

theorem available (P : Finset (Wire m h b d J)) (u : Owner m) (skip : u ∉ charge P) :
    (touched P).card < (m+m)*m ∧ clean P u := by
  by_cases few : (touched P).card < (m+m)*m
  · exact ⟨few, by simpa [charge, few] using skip⟩
  simp [charge, few] at skip

/-- A full unambiguous batch as a finite Boolean construction.
On every affine piece having at least one more eligible slot than
twice its codimension, the typical point count is bounded by the
number of passing points times the explicit width factor. -/
theorem realized (pos : 0 < m)
    (cap : (m+m)*2^(m+m) ≤ 2^b) (name : (m+m)*m ≤ 2^d) (h : ℕ) :
    ∃ (r : Rank m) (e : Codes m b d),
      (∀ a : Term m, (watch r a).card ≤ 6*(m+m)) ∧
      (∀ (J : Type) (x : Input (Wire m h b d J)) (u v : Owner m),
        reads r e x u → reads r e x v → u = v) ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J]
        (C : Finset (Input (Wire m h b d J))) (S : Finset (Wire m h b d J)),
        Affine C → Graph C S → ∀ live : Finset (Owner m), 2*S.card < live.card →
          (C.filter (Typical (signalsBlock m h b d J))).card ≤
            (C.filter fun x => ∃ u ∈ live, reads r e x u).card *
              2^(b+d+6*(m+m)*(2*h)) := by
  obtain ⟨r,small⟩ := Rankings.short pos
  obtain ⟨e⟩ := codes cap name
  refine ⟨r,e,small,fun _ _ _ _ => only_one,?_⟩
  intro J _ _ C S aff g live many
  let D := signalsBlock m h b d J
  let wins := fun x => ∃ u ∈ live, reads r e (x : Input (Wire m h b d J)) u
  let width := b+d+6*(m+m)*(2*h)
  have local_bound : ∀ A : Finset (Input (Wire m h b d J)), ∀ P,
      Affine A → Graph A P → P.card ≤ 2*S.card → Protected D A P →
      (∃ x ∈ A, Typical D x ∧ True) →
      ∃ T : Finset (Wire m h b d J), T.card ≤ width ∧ (∀ i ∈ T, i ∉ P) ∧
        ∃ p, ∀ y ∈ A, Agrees T y p → wins y := by
    intro A P _ _ low safe _
    have miss : ¬ live ⊆ charge P :=
      fun sub => (not_lt_of_ge ((card_le_card sub).trans ((charge_size pos P).trans low))) many
    obtain ⟨u,mem,us⟩ := not_subset.mp miss
    obtain ⟨few,openSlot⟩ := available P u us
    obtain ⟨T,p,size,free,force⟩ := force_owner small e pos safe few u openSlot
    exact ⟨T,size,free,p,fun y hy fix => ⟨u,mem,force y hy fix⟩⟩
  simpa only [and_true,D,wins,width] using
    refine_bound D aff g (fun _ => True) wins local_bound

end Direct.Batch
