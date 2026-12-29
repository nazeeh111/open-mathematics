import Direct.FairCell

/-! Composing disjoint subcube partitions and arbitrary certificate
lower bounds. Coordinates are grouped into independent blocks. -/

open Finset UniformBarrier
noncomputable section
namespace Direct.UniformCost
set_option maxHeartbeats 1100000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {f : Input I → Bool} {g : Input J → Bool} {m k : ℕ}

def pack (s : Finset I) (T : I → Finset J) : Finset (I × J) :=
  s.biUnion (fun i => (T i).image (fun j => (i,j)))

theorem pack_mem {s : Finset I} {T : I → Finset J} {i : I} {j : J} :
    (i,j) ∈ pack s T ↔ i ∈ s ∧ j ∈ T i := by
  simp [pack]

theorem pack_size (s : Finset I) (T : I → Finset J) :
    (pack s T).card = ∑ i ∈ s, (T i).card := by
  unfold pack
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i _
    apply card_image_of_injective
    exact fun a b h => (Prod.mk.inj h).2
  intro i _ j _ hij
  apply disjoint_left.mpr
  rintro x hi hj
  obtain ⟨y,_,ei⟩ := mem_image.mp hi
  obtain ⟨z,_,ej⟩ := mem_image.mp hj
  exact hij (Prod.mk.inj (ei.trans ej.symm)).1

def outputs (g : Input J → Bool) (x : Input (I × J)) : Input I :=
  fun i => g (block x i)

namespace Cells
variable (P : Cells f m) (Q : Cells g k)
def combined (x : Input (I × J)) : Finset (I × J) :=
  pack (P.pins (outputs g x)) (fun i => Q.pins (block x i))

def comp (P : Cells f m) (Q : Cells g k) : Cells (compose f g) (m*k) where
  pins := combined P Q
  width x := by
    simp [combined,pack_size,Q.width,P.width]
  stable := by
    intro x y agree
    have h (i : I) (hi : i ∈ P.pins (outputs g x)) :
        Q.pins (block x i) = Q.pins (block y i) ∧ outputs g x i = outputs g y i :=
      Q.stable _ _ (fun j hj => agree (i,j) (pack_mem.mpr ⟨hi,hj⟩))
    obtain ⟨sp,ans⟩ := P.stable (outputs g x) (outputs g y) (fun i hi => (h i hi).2)
    refine ⟨?_,ans⟩
    ext ⟨i,j⟩
    simp only [combined,pack_mem,← sp]
    by_cases hi : i ∈ P.pins (outputs g x)
    · rw [(h i hi).1]
    simp [hi]
end Cells

variable [Fintype I] [Fintype J]

theorem Lower.comp (P : Lower f m) (Q : Lower g k) : Lower (compose f g) (m*k) := by
  intro x S mono
  let T (i : I) := univ.filter fun j : J => (i,j) ∈ S
  let U := univ.filter (fun i => k ≤ (T i).card)
  have outer : m ≤ U.card := by
    apply P (outputs g x)
    intro v hv
    have possible (i : I) :
        ∃ y : Input J, (∀ j ∈ T i, block x i j = y j) ∧ g y = v i := by
      by_cases e : outputs g x i = v i
      · exact ⟨block x i, fun _ _ => rfl,e⟩
      by_contra imp
      have fixed (y : Input J) (a : ∀ j ∈ T i, block x i j = y j) :
          g (block x i) = g y := by
        have b : g y ≠ v i := fun h => imp ⟨y,a,h⟩
        change g (block x i) ≠ v i at e
        have eq (a b c : Bool) (ha : a ≠ c) (hb : b ≠ c) : a = b := by
          cases a <;> cases b <;> cases c <;> first | rfl | contradiction
        exact eq _ _ _ e b
      have big := Q (block x i) (T i) fixed
      exact e (hv i (mem_filter.mpr ⟨mem_univ _,big⟩))
    choose y hy val using possible
    let z : Input (I × J) := fun p => y p.1 p.2
    have e : outputs g z = v := funext val
    have a : compose f g x = compose f g z := by
      apply mono
      rintro ⟨i,j⟩ hi
      exact hy i j (mem_filter.mpr ⟨mem_univ _,hi⟩)
    change f (outputs g x) = f (outputs g z) at a
    rwa [e] at a
  have sub : pack U T ⊆ S := by
    rintro ⟨i,j⟩ h
    exact (mem_filter.mp (pack_mem.mp h).2).2
  calc
    _ ≤ U.card*k := Nat.mul_le_mul_right k outer
    _ = ∑ _ ∈ U, k := by simp
    _ ≤ ∑ i ∈ U, (T i).card := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ = (pack U T).card := (pack_size U T).symm
    _ ≤ _ := card_le_card sub

end Direct.UniformCost
