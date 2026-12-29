import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Packing disjoint certificates in a sparse increasing section

A word is its set of ones. Pinning all positions in P high leaves an
interval above P. Short certificates are only required on those intervals
here. The paper asks for them on all faces, so it also applies this
argument to the dual and to restrictions created by the learner.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Controls

variable {I : Type} {f : Finset I → Prop} {w t : ℕ}
set_option maxHeartbeats 500000

/-- After pinning P high, some further pins give a constant subcube. -/
def Short (f : Finset I → Prop) (w : ℕ) : Prop :=
  ∀ P, ∃ A B : Finset I, Disjoint P (A ∪ B) ∧ Disjoint A B ∧
    (A ∪ B).card ≤ w ∧ ∃ b : Prop, ∀ Z, P ∪ A ⊆ Z → Disjoint Z B → (f Z ↔ b)

/-- The positions in S, all pinned low, force a negative answer. -/
def Rejects (f : Finset I → Prop) (S : Finset I) : Prop :=
  ∀ Z, Disjoint Z S → ¬ f Z

/-- All sets in F are small negative certificates, avoiding the old pins.
Any two distinct sets have no common position. -/
def Packing (f : Finset I → Prop) (w : ℕ) (P : Finset I) (F : Finset (Finset I)) : Prop :=
  (∀ S ∈ F, Disjoint P S ∧ S.card ≤ w ∧ Rejects f S) ∧
  ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T

theorem next (inc : Monotone f) (short : Short f w) {P : Finset I}
    (rare : ∀ Z, f Z → P.card + w < Z.card) :
    ∃ S, Disjoint P S ∧ S.card ≤ w ∧ Rejects f S := by
  obtain ⟨A,B,hP,hAB,width,b,const⟩ := short P
  have hPB : Disjoint P B := (disjoint_union_right.mp hP).2
  have smallA : A.card ≤ w := le_trans (card_le_card subset_union_left) width
  have smallB : B.card ≤ w := le_trans (card_le_card subset_union_right) width
  have neg : ¬ b := by
    intro yes
    have pos := (const (P ∪ A) Subset.rfl (disjoint_union_left.mpr ⟨hPB,hAB⟩)).mpr yes
    exact (not_lt_of_ge ((card_union_le P A).trans
      (Nat.add_le_add_left smallA P.card))) (rare (P ∪ A) pos)
  refine ⟨B,hPB,smallB,?_⟩
  intro Z hZ pos
  apply neg
  have d : Disjoint (P ∪ A ∪ Z) B :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hPB,hAB⟩,hZ⟩
  exact (const _ subset_union_left d).mp (inc subset_union_right pos)

theorem pack (inc : Monotone f) (short : Short f w) (pos : ∃ Z, f Z)
    (t : ℕ) (P : Finset I) (rare : ∀ Z, f Z → P.card + w*t < Z.card) :
    ∃ F, F.card = t ∧ Packing f w P F := by
  induction t generalizing P with
  | zero => exact ⟨∅,rfl,by simp [Packing]⟩
  | succ t ih =>
    obtain ⟨S,d,size,no⟩ := next inc short (P:=P) (by
      intro Z y
      specialize rare Z y
      rw [Nat.mul_succ] at rare
      omega)
    obtain ⟨F,count,ok,pairs⟩ := ih (P ∪ S) (by
      intro Z y
      specialize rare Z y
      rw [Nat.mul_succ] at rare
      have := card_union_le P S
      omega)
    have apart (T) (hT : T ∈ F) : Disjoint S T :=
      (disjoint_union_left.mp (ok T hT).1).2
    have fresh : S ∉ F := by
      intro h
      have empty : S = ∅ := disjoint_self.mp (apart S h)
      obtain ⟨Z,y⟩ := pos
      exact no Z (by simp [empty]) y
    refine ⟨insert S F, by rw [card_insert_of_not_mem fresh,count],?_,?_⟩
    · intro T hT
      rcases mem_insert.mp hT with rfl | old
      · exact ⟨d,size,no⟩
      exact ⟨(disjoint_union_left.mp (ok T old).1).1, (ok T old).2⟩
    · intro T hT U hU different
      rcases mem_insert.mp hT with h | old
      · subst T
        exact apart U ((mem_insert.mp hU).resolve_left (Ne.symm different))
      rcases mem_insert.mp hU with h | prev
      · subst U
        exact (apart T old).symm
      exact pairs T old U prev different

variable [Fintype I]

def positives (f : Finset I → Prop) : Finset (Finset I) :=
  (univ : Finset I).powerset.filter f

theorem forced_mass (inc : Monotone f) {S : Finset I} (yes : f S) :
    2^Fintype.card I ≤ 2^S.card * (positives f).card := by
  have c : ((univ \ S).powerset).card ≤ (positives f).card := by
    apply card_le_card_of_injOn (fun T => S ∪ T)
    · intro T _
      exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),inc subset_union_left yes⟩
    · intro T hT U hU e
      have st : T ⊆ univ \ S := mem_powerset.mp hT
      have su : U ⊆ univ \ S := mem_powerset.mp hU
      change S ∪ T = S ∪ U at e
      ext i
      constructor
      · intro it
        have u : i ∈ S ∪ U := e ▸ mem_union.mpr (Or.inr it)
        exact (mem_union.mp u).resolve_left (mem_sdiff.mp (st it)).2
      · intro iu
        have v : i ∈ S ∪ T := e.symm ▸ mem_union.mpr (Or.inr iu)
        exact (mem_union.mp v).resolve_left (mem_sdiff.mp (su iu)).2
  have count : S.card + (univ \ S).card = Fintype.card I := by
    have d : Disjoint S (univ \ S) := by
      exact disjoint_left.mpr (fun _ i j => (mem_sdiff.mp j).2 i)
    have u : S ∪ (univ \ S) = univ := by
      ext i
      by_cases hi : i ∈ S <;> simp [hi]
    rw [← card_union_of_disjoint d,u,card_univ]
  calc
    2^Fintype.card I = 2^S.card * ((univ \ S).powerset).card := by
      rw [card_powerset,← pow_add,count]
    _ ≤ _ := Nat.mul_le_mul_left _ c

theorem from_count (inc : Monotone f) (short : Short f w) (pos : ∃ Z, f Z)
    (small : 2^(w*t) * (positives f).card < 2^Fintype.card I) :
    ∃ F, F.card = t ∧ Packing f w ∅ F := by
  apply pack inc short pos
  intro Z y
  simp only [card_empty,Nat.zero_add]
  by_contra! le
  exact (Nat.not_le_of_gt small) ((forced_mass inc y).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) le)))

end Direct.Controls
