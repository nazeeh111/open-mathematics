import Direct.AddressShared

/-!
# Packing minimal repairs and keeping the records
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

theorem shrink {S : Finset I} (h : f S) :
    ∃ X, X ⊆ S ∧ Prime f X := by
  let F := S.powerset.filter f
  have mem : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩
  obtain ⟨x,hx,best⟩ := exists_min_image F card ⟨S,mem⟩
  obtain ⟨le,ok⟩ := mem_filter.mp hx
  have sub := mem_powerset.mp le
  refine ⟨x,sub,ok,fun y yl yn => eq_of_subset_of_card_le yl ?_⟩
  exact best _ (mem_filter.mpr ⟨mem_powerset.mpr (yl.trans sub),yn⟩)

/-- Any fixed way of taking a minimal subset. -/
def reduce (f : Finset I → Prop) (S : Finset I) (h : f S) := (shrink h).choose

theorem reduce_spec (h : f X) : reduce f X h ⊆ X ∧ Prime f (reduce f X h) :=
  (shrink h).choose_spec

def pack (f : Finset I → Prop) : ℕ → Finset I → Finset (Finset I)
| 0, _ => ∅
| n+1, S =>
  if h : f S then
    let Z := reduce f S h
    insert Z (pack f n (S \ Z))
  else ∅

theorem pack_member {n : ℕ} (a : X ∈ pack f n U) : X ⊆ U ∧ Prime f X := by
  induction n generalizing U with
  | zero => simp [pack] at a
  | succ n ih =>
    rw [pack] at a
    split at a
    · rename_i h
      rcases mem_insert.mp a with rfl|b
      · exact reduce_spec h
      · obtain ⟨sub,g⟩ := ih b
        exact ⟨sub.trans sdiff_subset,g⟩
    · simp at a

/-- Greedy disjoint packing hits every positive set, including a set whose
positions are unknown. -/
theorem pack_hits (inc : Monotone f) (neg : ¬f ∅) {n : ℕ} (budget : U.card ≤ n)
    (ok : Y ⊆ U) (pos : f Y) : ∃ X ∈ pack f n U, ¬Disjoint X Y := by
  induction n generalizing U with
  | zero =>
    have e : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero budget)
    apply False.elim
    exact neg (e ▸ inc ok pos)
  | succ n ih =>
    have go := inc ok pos
    let Z := reduce f U go
    have sub : Z ⊆ U := (reduce_spec go).1
    have hit : f Z := (reduce_spec go).2.1
    rw [pack,dif_pos go]
    by_cases avoid : Disjoint Z Y
    · have smaller : U \ Z ⊂ U := by
        refine ssubset_def.mpr ⟨sdiff_subset,fun h => neg ?_⟩
        have e : Z = ∅ := not_nonempty_iff_eq_empty.mp
          (fun ⟨_,hz⟩ => (mem_sdiff.mp (h (sub hz))).2 hz)
        rwa [e] at hit
      have less := card_lt_card smaller
      have still : Y ⊆ U \ Z :=
        fun z hz => mem_sdiff.mpr ⟨ok hz,disjoint_left.mp avoid.symm hz⟩
      obtain ⟨q,ha,hb⟩ := ih (by omega : (U \ Z).card ≤ n) still
      exact ⟨q,mem_insert_of_mem ha,hb⟩
    · exact ⟨Z,mem_insert_self _ _,avoid⟩

def records (f : Finset I → Prop) (U P : Finset I) : Finset (Finset I) :=
  P.biUnion fun i => pack (fun Z => f (P.erase i ∪ Z)) U.card (U \ P)

theorem recorded (q : X ∈ records f U P) :
    X ⊆ U \ P ∧ (repaired f P X).Nonempty := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp q
  obtain ⟨l,r⟩ := pack_member h
  exact ⟨l,i,mem_repaired.mpr ⟨hi,r⟩⟩

end Direct.Address
