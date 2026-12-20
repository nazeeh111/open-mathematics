import Direct.BandPolynomial
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Count the common path event on two independent uniform Boolean tables. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I : Type} [DecidableEq I] [Fintype I]

abbrev sample (I : Type) := Input I × Input I

def trials (I : Type) [DecidableEq I] [Fintype I] := Fintype.card (Input I)

def box (S : Finset I) (a : Input I) :=
  univ.filter (fun x : Input I => Agrees S x a)

theorem box_size (S : Finset I) (a : Input I) :
    (box S a).card * 2^S.card = trials I := by
  apply le_antisymm
  · exact pinned_bound (box S a) S a fun _ hx => (mem_filter.mp hx).2
  have k := refill_bound univ (box S a) S a (by
    intro x _
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro j hj
    simp [overwrite,hj])
  simpa [trials] using k

def marks (S : Finset I) (a x : Input I) := S.filter (fun j => x j = a j)

def pattern (a : Input I) (L : Finset I) : Input I :=
  fun j => if j ∈ L then a j else !(a j)

omit [Fintype I] in
theorem fiber {S L : Finset I} (h : L ⊆ S) (a x : Input I) :
    marks S a x = L ↔ Agrees S x (pattern a L) := by
  constructor
  · intro e j hj
    have eq : x j = a j ↔ j ∈ L := by
      rw [← e]
      simp [marks,hj]
    by_cases p : j ∈ L
    · simp [pattern,p,eq.mpr p]
    have u := mt eq.mp p
    simp only [pattern,p,if_false]
    revert u
    cases x j <;> cases a j <;> simp
  intro q
  ext j
  by_cases hj : j ∈ S
  · specialize q j hj
    by_cases p : j ∈ L <;> simp [marks,hj,p,q,pattern]
  have hp : j ∉ L := mt (@h j) hj
  simp [marks,hj,hp]

def slice (S L : Finset I) (a b : Input I) : Finset (sample I) :=
  box S (pattern a L) ×ˢ box (S \ L) b

theorem slice_size {S L : Finset I} (h : L ⊆ S) (a b : Input I) :
    (slice S L a b).card * 4^S.card = (trials I)^2 * 2^L.card := by
  rw [slice,card_product,show (4:ℕ) = 2*2 from rfl,mul_pow]
  have e : (2:ℕ)^S.card = 2^(S \ L).card * 2^L.card := by
    rw [← pow_add,card_sdiff_add_card_eq_card h]
  calc
    _ = ((box S (pattern a L)).card * 2^S.card) *
        ((box (S \ L) b).card * (2^(S \ L).card * 2^L.card)) := by
      conv => rhs; rw [← e]
      ring
    _ = _ := by rw [← mul_assoc (box (S \ L) b).card,box_size,box_size];ring

def hits (S : Finset I) (a b : Input I) (d : ℕ) (w : sample I) : Prop :=
  d ≤ (marks S a w.1).card ∧ Agrees (S \ marks S a w.1) w.2 b

def cone (S : Finset I) (a b : Input I) (d : ℕ) :=
  univ.filter (hits S a b d)

theorem group_slice {S L : Finset I} (h : L ⊆ S) (a b : Input I) (d : ℕ) :
    ((cone S a b d).filter fun w => marks S a w.1 = L) =
      if d ≤ L.card then slice S L a b else ∅ := by
  ext w
  by_cases hd : d ≤ L.card <;> by_cases he : marks S a w.1 = L <;>
    simp [cone,hits,slice,box,hd,← fiber h,he]

def tally (l d : ℕ) : ℕ :=
  ∑ m ∈ range (l+1), l.choose m * (if d ≤ m then 2^m else 0)

theorem cone_size (S : Finset I) (a b : Input I) (d : ℕ) :
    (cone S a b d).card * 4^S.card = (trials I)^2 * tally S.card d := by
  let X := cone S a b d
  have parts := sum_fiberwise_of_maps_to (s := X) (t := S.powerset)
    (g := fun w => marks S a w.1)
    (fun _ _ => mem_powerset.mpr (filter_subset _ _)) (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at parts
  change X.card * _ = _
  rw [← parts,sum_mul]
  calc
    _ = ∑ L ∈ S.powerset, (trials I)^2 * (if d ≤ L.card then 2^L.card else 0) := by
      refine sum_congr rfl ?_
      intro L hL
      have h := mem_powerset.mp hL
      dsimp [X]
      rw [group_slice h]
      split
      · exact slice_size h _ _
      simp
    _ = _ := by
      rw [sum_powerset,tally,mul_sum]
      refine sum_congr rfl ?_
      intro j _
      calc
        _ = ∑ _L ∈ powersetCard j S, (trials I)^2 * (if d ≤ j then 2^j else 0) := by
          exact sum_congr rfl fun L hL => by rw [(mem_powersetCard.mp hL).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_powersetCard];ring

end Direct.Anchor
