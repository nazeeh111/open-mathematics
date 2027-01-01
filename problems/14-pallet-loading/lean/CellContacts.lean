import CellPins
import CellRanks

/-!
A contact's starting residue is determined by its index among
contacts of the same length. Selection at a probe reads only the
number of opposite predecessors. All indices start at zero.
-/
namespace PalletLoading.Cells

variable {a b W H p q i j y k : ℕ} {s : List Piece} {t : Bool}

theorem Line.extent (h : Line a b p q s) (t : Bool) :
    q = p + width a b t * number t s + other a b t * number (!t) s := by
  induction h with
  | nil => simp [number]
  | cons e tail ih =>
    by_cases he : e.kind = t
    · have ne : e.kind ≠ !t := by simp [he]
      rw [he] at ih
      rw [number,number,if_pos he,if_neg ne,Nat.mul_succ]
      omega
    · have eq : e.kind = !t := by
        cases t <;> cases kind : e.kind <;> simp [kind] at he ⊢
      rw [width_flip a b he] at ih
      rw [number,number,if_neg he,if_pos eq,Nat.mul_succ]
      omega

theorem Line.beginning {l r : List Piece} {u : Piece}
    (h : Line a b p q (l ++ u::r)) : Line a b p u.start l := by
  induction l generalizing p with
  | nil =>
    cases h
    exact .nil _
  | cons d s ih =>
    cases h with
    | cons _ tail => exact .cons d (ih tail)

theorem hit_persists {m x z : ℕ} (live : hit m x p = 1)
    (le : x ≤ z) (same : x % m = z % m) : hit m z p = 1 := by
  unfold hit at live ⊢
  split at live
  · rename_i e
    exact if_pos ⟨e.1.trans le,e.2.trans same⟩
  · contradiction

namespace Section

variable {e : Tape} {f : Contact}

/-- i preceding contacts of the same kind, j of the other kind. -/
def Placed (e : Tape) (f : Contact) (i j : ℕ) : Prop :=
  ∃ l r, e.contacts = l ++ f::r ∧
    number f.face.kind (l.map Contact.face) = i ∧
    number (!f.face.kind) (l.map Contact.face) = j

theorem Placed.mem (pos : Placed e f i j) : f ∈ e.contacts := by
  obtain ⟨l,r,h,_,_⟩ := pos
  rw [h]
  exact List.mem_append.mpr (.inr List.mem_cons_self)

theorem Placed.origin (proper : Proper a b W H e) (pos : Placed e f i j) :
    f.face.start = e.low.extent + width a b f.face.kind * i +
      other a b f.face.kind * j := by
  have active : e.wall = false := by
    cases t : e.wall with
    | false => rfl
    | true =>
      have := pos.mem
      rw [(proper.empty t).2.2] at this
      simp at this
  obtain ⟨l,r,h,oh,ot⟩ := pos
  have line := proper.fills active
  rw [h,List.map_append,List.map_cons] at line
  simpa only [oh,ot] using line.beginning.extent f.face.kind

/-- The key is independent of the number of opposite predecessors. -/
theorem Placed.residue (proper : Proper a b W H e) (pos : Placed e f i j) :
    f.face.start % other a b f.face.kind =
      (e.low.extent + width a b f.face.kind * i) % other a b f.face.kind := by
  rw [pos.origin proper,Nat.add_mul_mod_self_left]

theorem Placed.chosen (pa : 0 < a) (pb : 0 < b)
    (proper : Proper a b W H e) (pos : Placed e f i j)
    (atY : y = e.low.extent + width a b f.face.kind * i + other a b f.face.kind * k) :
    aligned a b y f.face = 1 ↔ j ≤ k := by
  have hm : 0 < other a b f.face.kind := by cases f.face.kind; exact pa; exact pb
  have cmp : f.face.start ≤ y ↔ j ≤ k := by
    rw [pos.origin proper,atY,Nat.add_le_add_iff_left,Nat.mul_le_mul_left_iff hm]
  have eq := pos.residue proper
  have co : f.face.start % other a b f.face.kind = y % other a b f.face.kind := by
    rw [eq,atY,Nat.add_mul_mod_self_left]
  simp [aligned,hit,cmp,co]

/-- An active contact must be the addressed candidate of its type.
This includes orderings in which the opposite type has no candidate. -/
theorem Placed.only (cop : a.Coprime b) (small : y < a*b)
    (proper : Proper a b W H e) (pos : Placed e f i j)
    (target : y = e.low.extent + width a b f.face.kind * p + other a b f.face.kind * k)
    (active : aligned a b y f.face = 1) : i = p ∧ j ≤ k := by
  have cp : (width a b f.face.kind).Coprime (other a b f.face.kind) := by
    cases f.face.kind
    · exact cop.symm
    · exact cop
  have sy : y < width a b f.face.kind * other a b f.face.kind := by
    cases f.face.kind
    · simpa only [width,other,Bool.false_eq_true,if_false,Nat.mul_comm] using small
    · exact small
  unfold aligned hit at active
  split at active
  · rename_i e'
    obtain ⟨u,hu⟩ := (hits_iff _ _ _).mp e'
    have eq : y = e.low.extent + width a b f.face.kind * i +
        other a b f.face.kind * (j+u) := by
      rw [hu,pos.origin proper,Nat.mul_add,Nat.add_assoc]
    obtain ⟨hi,hk⟩ := unique_repr cp sy eq target
    exact ⟨hi,by omega⟩
  · contradiction

theorem terminal_fixed (proper : Proper a b W H e) (on : e.wall = false)
    (sameType : i < number t (e.contacts.map Contact.face))
    (otherType : j < number (!t) (e.contacts.map Contact.face))
    (atY : y = e.low.extent + width a b t*i + other a b t*j) :
    y+a+b ≤ W := by
  have whole := (proper.fills on).extent t
  have l := Nat.mul_le_mul_left (width a b t) (show i+1 ≤ _ from sameType)
  have r := Nat.mul_le_mul_left (other a b t) (show j+1 ≤ _ from otherType)
  rw [Nat.mul_succ] at l r
  have := axes_sum a b t
  omega

end Section
end PalletLoading.Cells
