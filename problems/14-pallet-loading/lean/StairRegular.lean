import StairBoundary
import StairTree

/-! The row invariant survives both joins of every slicing tree.
At a horizontal cut the two full boundary rows force a full
marked row. At a vertical cut both subtrees inherit every full
row and the same strict bound on deficits. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs.Rack
open Finset

variable {d W H U V k l K L : ℕ}

theorem regular_beside (P : Rack d W H k l) (Q : Rack d U H K L)
    (p : P.Regular) (q : Q.Regular) : (P.beside Q).Regular := by
  intro eq full near t ht
  have first : ∀ i<H, i ∉ marks d → P.cost i=W ∧ Q.cost i=U := by
    intro i hi off
    have f := full i hi off
    rw [beside_eq] at f
    have x := P.bound i
    have y := Q.bound i
    omega
  have second : ∀ i<H, W<P.cost i+(d-1) ∧ U<Q.cost i+(d-1) := by
    intro i hi
    have f := near i hi
    rw [beside_eq] at f
    have x := P.bound i
    have y := Q.bound i
    omega
  rw [beside_eq,p eq (fun i hi no => (first i hi no).1) (fun i hi => (second i hi).1) t ht,
    q eq (fun i hi no => (first i hi no).2) (fun i hi => (second i hi).2) t ht]

private theorem saturated (P : Rack d W H k l) (eq : H=height d)
    (full : ∀ t<H, t ∉ marks d → P.cost t=W) (near : ∀ t<H, W<P.cost t+(d-1))
    (hit : ∃ t ∈ marks d, P.cost t=W) : ∀ t<H, P.cost t=W := by
  subst H
  exact P.propagate full near hit

theorem regular_above (hd : 3≤d) (P : Rack d W H k l) (Q : Rack d W V K L)
    (p : P.Regular) (q : Q.Regular) : (P.above Q).Regular := by
  intro total full near
  rcases eq_zero_or_pos H with z|h
  · subst H
    have empty (t : ℕ) : (P.above Q).cost t=Q.cost t := by
      rw [top P Q (Nat.zero_le _),Nat.sub_zero]
    simp only [zero_add,empty] at total full near ⊢
    exact q total full near
  rcases eq_zero_or_pos V with z|v
  · subst V
    intro t ht
    rw [bottom P Q (show t<H from ht)]
    apply p total _ _ t ht
    · intro i hi no
      simpa only [bottom P Q hi] using full i hi no
    · intro i hi
      simpa only [bottom P Q hi] using near i hi
  obtain ⟨below,above⟩ := next_to_cut hd P Q total h v full near
  apply saturated (P.above Q) total full near
  obtain ⟨t,mem,place⟩ := close_mark (by omega : 0<d) h (by omega)
  refine ⟨t,mem,?_⟩
  rcases place with ⟨low,inside⟩|⟨high,inside⟩
  · rw [bottom P Q low]
    have z := end_jump P low inside
    have cap := P.bound t
    omega
  · rw [top P Q high]
    have z := start_jump Q (by omega : t-H<d)
    have cap := Q.bound (t-H)
    omega

private def empty (d W H : ℕ) : Rack d W H 0 0 where
  I := Unit
  S := ∅
  T := ∅
  B := fun _ => ⟨0,0,0⟩
  dis := by simp
  hor := by simp
  ver := by simp
  first := by simp
  second := by simp
  limit := by simp [active]

private theorem unit_load (s t : ℕ) : (Band.mk 0 1 1).load s t≤1 := by
  unfold Band.load
  split <;> simp

private def square (d : ℕ) : Rack d d d 1 0 where
  I := Unit
  S := {()}
  T := ∅
  B := fun _ => ⟨0,1,1⟩
  dis := by simp
  hor := by simp [Band.mass]
  ver := by simp
  first := by simp [Band.high]
  second := by simp
  limit := by
    intro t
    simpa [active] using Nat.mul_le_mul_left d (unit_load d t)

private def verticalTile (d : ℕ) : Rack d (d-1) (d+1) 0 1 where
  I := Unit
  S := ∅
  T := {()}
  B := fun _ => ⟨0,1,1⟩
  dis := by simp
  hor := by simp
  ver := by simp [Band.mass]
  first := by simp
  second := by simp [Band.high]
  limit := by
    intro t
    simpa [active] using Nat.mul_le_mul_left (d-1) (unit_load (d+1) t)

theorem of_tree (hd : 3≤d) (p : Tree d d (d-1) (d+1) W H k l) :
    ∃ P : Rack d W H k l, P.Regular := by
  have high : d+1<height d := by
    unfold height
    linarith only [hd,Nat.mul_le_mul_right (d+2) hd]
  induction p with
  | empty W H =>
    refine ⟨empty d W H,?_⟩
    intro eq full _ t _
    have zero : (0:ℕ) ∉ marks d := by
      intro z
      obtain ⟨i,mem,e⟩ := mem_image.mp z
      have low := (mark_room d (mem_range.mp mem)).1
      omega
    have old := full 0 (by omega) zero
    simpa [cost,empty,active] using old
  | hor => exact ⟨square d,fun e => False.elim (by omega)⟩
  | ver => exact ⟨verticalTile d,fun e => False.elim (by omega)⟩
  | beside _ _ left right =>
    obtain ⟨P,u⟩ := left
    obtain ⟨Q,v⟩ := right
    exact ⟨_,regular_beside P Q u v⟩
  | above _ _ bottom top =>
    obtain ⟨P,u⟩ := bottom
    obtain ⟨Q,v⟩ := top
    exact ⟨_,regular_above hd P Q u v⟩

#print axioms regular_beside
#print axioms regular_above
#print axioms of_tree
end PalletLoading.Support.Sampling.Profile.Stairs.Rack
