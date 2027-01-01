import Monotone.GuardFee

/-!
Eliminate low pairs from a comparison tree. When a new pair is read,
choose its inspected bit against the prediction. Fix the other bit low.
The resulting high-only strategy is a single tree for all inputs.
-/
namespace CubeTree.PairLift
open Finset
variable {I J : Type}

inductive Test (I J : Type) where
  | leaf (v : Bool)
  | high (i : I) (prediction : Bool) (next : Bool → Test I J)
  | low (j : J) (side prediction : Bool) (next : Bool → Test I J)

abbrev Pairs (J : Type) := J → Bool → Bool

def closedPairs (y : Pairs J) := ∀ j, ¬ (y j false = true ∧ y j true = true)

def run (x : I → Bool) (y : Pairs J) : Test I J → Bool
  | .leaf b => b
  | .high i _ f => run x y (f (x i))
  | .low j b _ f => run x y (f (y j b))

/-- The maximum continuation cost in the given prediction tree. -/
def worst (w : I → ℕ) : Test I J → ℕ
  | .leaf _ => 0
  | .high i p f => w i + max (worst w (f p)) (1 + worst w (f (!p)))
  | .low _ _ p f => max (worst w (f p)) (1 + worst w (f (!p)))

inductive Policy (I J : Type) where
  | leaf (v : Bool) (seen : Finset J) (assignment : Pairs J)
  | high (i : I) (next : Bool → Policy I J)

/-- A leaf retains a compatible completion, including the replies
given on earlier tests. This record is for the proof only. -/
structure Log (I J : Type) where
  v : Bool
  seen : Finset J
  assignment : Pairs J
  asked : Finset I

variable [DecidableEq I] [DecidableEq J]

def play (x : I → Bool) : Policy I J → Log I J
  | .leaf b S y => ⟨b,S,y,∅⟩
  | .high i f =>
    let L := play x (f (x i))
    {L with asked := insert i L.asked}

def setBit (y : Pairs J) (j : J) (b p : Bool) : Pairs J :=
  fun k a => if k = j then (if a = b then !p else false) else y k a

theorem stays (y : Pairs J) (j : J) (b p : Bool) (cl : closedPairs y) :
    closedPairs (setBit y j b p) := by
  intro k
  by_cases h : k = j
  · cases b <;> simp [setBit,h]
  simpa [setBit,h] using cl k

def erase (y : Pairs J) (S : Finset J) : Test I J → Policy I J
  | .leaf b => .leaf b S y
  | .high i _ f => .high i (fun b => erase y S (f b))
  | .low j b p f =>
    if j ∈ S then erase y S (f (y j b))
    else erase (setBit y j b p) (insert j S) (f (!p))

/-- Every extension agreeing with the tests along this path has
the same output. The record respects the previous assignments. -/
structure Sound (t : Test I J) (y : Pairs J) (S : Finset J)
    (x : I → Bool) (L : Log I J) : Prop where
  includes : S ⊆ L.seen
  agrees : ∀ j ∈ S, L.assignment j = y j
  shut : closedPairs L.assignment
  correct : ∀ (u : I → Bool) (z : Pairs J), (∀ i ∈ L.asked, u i = x i) →
    (∀ j ∈ L.seen, z j = L.assignment j) → run u z t = L.v

theorem sound (t : Test I J) (y : Pairs J) (S : Finset J)
    (x : I → Bool) (cl : closedPairs y) :
    Sound t y S x (play x (erase y S t)) := by
  induction t generalizing y S with
  | leaf b =>
    exact ⟨Subset.rfl,fun _ _ => rfl,cl,fun _ _ _ _ => rfl⟩
  | high i p f ih =>
    have h := ih (x i) y S cl
    refine ⟨h.includes,h.agrees,h.shut,?_⟩
    intro u z hu hz
    rw [run,hu i (mem_insert_self _ _)]
    exact h.correct u z (fun k hk => hu k (mem_insert_of_mem hk)) hz
  | low j b p f ih =>
    rw [erase]
    split
    next hj =>
      have h := ih (y j b) y S cl
      refine ⟨h.includes,h.agrees,h.shut,?_⟩
      intro u z hu hz
      rw [run,hz j (h.includes hj),h.agrees j hj]
      exact h.correct u z hu hz
    next hj =>
      have h := ih (!p) (setBit y j b p) (insert j S) (stays y j b p cl)
      have here := mem_insert_self j S
      refine ⟨fun _ hu => h.includes (mem_insert_of_mem hu),?_,h.shut,?_⟩
      · intro k hk
        have ne : k ≠ j := fun eq => hj (eq ▸ hk)
        rw [h.agrees k (mem_insert_of_mem hk)]
        funext b'
        simp [setBit,ne]
      intro u z hu hz
      rw [run,hz j (h.includes here),h.agrees j here]
      simpa [setBit] using h.correct u z hu hz

theorem high_bill (w : I → ℕ) (i : I) (T : Finset I) :
    ∑ k ∈ insert i T, w k ≤ w i + ∑ k ∈ T, w k := by
  by_cases h : i ∈ T
  · rw [insert_eq_of_mem h]
    omega
  rw [sum_insert h]

theorem bill (t : Test I J) (y : Pairs J) (S : Finset J)
    (x : I → Bool) (w : I → ℕ) :
    let L := play x (erase y S t)
    (∑ k ∈ L.asked, w k) + L.seen.card ≤ S.card + worst w t := by
  induction t generalizing y S with
  | leaf b => simp [erase,play,worst]
  | high i p f ih =>
    simp only [erase,play,worst]
    have a := high_bill w i (play x (erase y S (f (x i)))).asked
    have h := ih (x i) y S
    dsimp only at h
    by_cases he : x i = p
    · rw [he] at a h ⊢
      omega
    have hm : x i = !p := by cases p <;> cases v : x i <;> simp_all
    rw [hm] at a h ⊢
    omega
  | low j b p f ih =>
    rw [erase,worst]
    split
    next hj =>
      have h := ih (y j b) y S
      dsimp only at h ⊢
      by_cases he : y j b = p
      · rw [he] at h ⊢
        omega
      have hm : y j b = !p := by cases p <;> cases v : y j b <;> simp_all
      rw [hm] at h ⊢
      omega
    next hj =>
      have h := ih (!p) (setBit y j b p) (insert j S)
      dsimp only at h ⊢
      rw [card_insert_of_not_mem hj] at h
      omega

end CubeTree.PairLift
