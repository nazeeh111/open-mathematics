import Monotone.Direction

/-! Trees of tests on control bits only. A budget pays at each leaf
for any one child which can still be selected there. Taking the largest
such charge lets us prune a subtree with constant output. -/

namespace CubeTree.Port
open Function Tree Cone Direction

variable {C I J : Type}

abbrev Labels (C I : Type) := (C → Bool) → Bool ⊕ I

def answer (t : Bool ⊕ I) (y : I → Bool) : Bool :=
  Sum.elim id y t

def region (S : Set (C → Bool)) (j : C) (b : Bool) : Set (C → Bool) :=
  {x ∈ S | x j = b}

/-- A derivation is a control tree. The subcubes may be empty. -/
inductive Cover (b : Bool) (L : Labels C I) (w : I → ℕ) :
    Set (C → Bool) → ℕ → Prop where
| finish {S : Set (C → Bool)} {k : ℕ} (z : Bool)
    (ok : ∀ x ∈ S, answer (L x) (fun _ => b) = z)
    (paid : z = b → 1 ≤ k)
    (pay : ∀ x ∈ S, ∀ i, L x = .inr i → w i ≤ k) : Cover b L w S k
| test {S : Set (C → Bool)} {k l r : ℕ} (j : C)
    (left : Cover b L w (region S j false) l)
    (right : Cover b L w (region S j true) r)
    (cap : l + r ≤ k) : Cover b L w S k

theorem enlarge {b : Bool} {L : Labels C I} {w v : I → ℕ} {u d k c : ℕ}
    {S : Set (C → Bool)} (prev : Cover b L v S d) (pos : 0 < u) (rise : u ≤ k)
    (scale : ∀ i, w i * u ≤ v i * k) (cash : d * k / u ≤ c) :
    Cover b L w S c := by
  induction prev generalizing c with
  | @finish S d z ok paid pay =>
    refine .finish z ok ?_ ?_
    · intro hz
      apply le_trans _ cash
      apply (Nat.le_div_iff_mul_le pos).mpr
      exact Nat.mul_le_mul (paid hz) rise
    intro x hx i hi
    exact ((Nat.le_div_iff_mul_le pos).mpr
      ((scale i).trans (Nat.mul_le_mul_right k (pay x hx i hi)))).trans cash
  | @test S d l r j _ _ cap ih il =>
    refine .test j (ih (c := l*k/u) le_rfl) (il (c := r*k/u) le_rfl) ?_
    apply le_trans _ cash
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.add_mul]
    calc
      _ ≤ l*k + r*k := Nat.add_le_add ((Nat.le_div_iff_mul_le pos).mp le_rfl) ((Nat.le_div_iff_mul_le pos).mp le_rfl)
      _ = (l+r)*k := (Nat.add_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right k cap

def compare (L : Labels C I) (S : Set (C → Bool)) (F : I → Partial J)
    (t : Tree (C ⊕ (I × J))) :=
  ∀ x ∈ S, ∀ (a : I → J → Bool) (y : I → Bool), (∀ i, F i (a i) (y i)) →
    t.eval (Sum.elim x (uncurry a)) = answer (L x) y

noncomputable def weights (b : Bool) (F : I → Partial J) (i : I) := price b (F i)

theorem at_end [DecidableEq I] {L : Labels C I} {S : Set (C → Bool)}
    {F : I → Partial J} {b z : Bool} (ok : compare L S F (.leaf z))
    (can : ∀ i, has (F i) b) :
    Cover b L (weights b F) S (Direction.count (J := C ⊕ (I × J)) b (.leaf z)) := by
  have agree : ∀ x ∈ S, ∀ y, Slot.possible F y → answer (L x) y = z := by
    intro x hx y hp
    unfold Slot.possible has at hp
    choose a ha using hp
    exact (ok x hx a y ha).symm
  have same (x) (hx : x ∈ S) := agree x hx (fun _ => b) can
  refine .finish z same ?_ ?_
  · intro ez; simp [Direction.count,ez]
  intro x hx i hi
  have e : b = z := by simpa [hi,answer] using same x hx
  rw [Direction.count,if_pos e.symm]
  apply Direction.unit
  intro a v ha
  have p : Slot.possible F (update (fun _ => b) i v) := by
    intro j
    by_cases h : j = i
    · subst j; simpa using (show has (F i) v from ⟨a,ha⟩)
    · simpa [update_of_ne h] using can j
  simpa [hi,answer,e] using agree x hx _ p

theorem descend [DecidableEq I] {L : Labels C I} {S : Set (C → Bool)}
    {F : I → Partial J} {i : I} {j : J} {l r : Tree (C ⊕ (I × J))}
    (ok : compare L S F (.ask (.inr (i,j)) l r)) (e : Bool) :
    compare L S (fix F i j e) (if e then r else l) := by
  intro x hx a y p
  have hi : cut (F i) j e (a i) (y i) := by simpa [fix] using p i
  have z := ok x hx a y (by
    intro m
    by_cases h : m = i
    · subst m; exact hi.1
    · simpa [fix,update_of_ne h] using p m)
  cases e <;> simpa [Tree.eval,uncurry,hi.2] using z

theorem simulate [DecidableEq I] {L : Labels C I} {S : Set (C → Bool)}
    {F : I → Partial J} (b : Bool) (t : Tree (C ⊕ (I × J))) (ok : compare L S F t)
    (fits : ∀ i, Slot.fits (F i)) (can : ∀ i, has (F i) b) :
    Cover b L (weights b F) S (Direction.count b t) := by
  induction t generalizing S F with
  | leaf z => exact at_end ok can
  | ask p l r left right =>
    cases p with
    | inl j =>
      rw [Direction.count]
      refine .test j (left ?_ fits can) (right ?_ fits can) le_rfl
      · intro x hx a y f
        simpa [Tree.eval,hx.2] using ok x hx.1 a y f
      · intro x hx a y f
        simpa [Tree.eval,hx.2] using ok x hx.1 a y f
    | inr ij =>
      obtain ⟨i,j⟩ := ij
      have sum := Direction.split b (fits i) j
      have use (e : Bool) (p : 0 < price b (cut (F i) j e))
          (bound : Direction.count b (if e then r else l) * price b (F i) ≤
            (Direction.count b l + Direction.count b r) * price b (cut (F i) j e)) :
          Cover b L (weights b F) S (Direction.count b l + Direction.count b r) := by
        have fit (m : I) : Slot.fits (fix F i j e m) := by
          by_cases h : m = i
          · subst m; simpa [fix] using (Slot.restrict (fits i) j e).1
          · simpa [fix,update_of_ne h] using fits m
        have keep := Slot.keep (F := F) (y := fun _ => b) can
          ((Direction.positive (b := b) (Slot.restrict (fits i) j e).1).mp p)
        have child : Cover b L (weights b (fix F i j e)) S
            (Direction.count b (if e then r else l)) := by
          cases e
          · exact left (descend ok false) fit keep
          · exact right (descend ok true) fit keep
        have floor_bound : Direction.count b (if e then r else l) * price b (F i) /
            price b (cut (F i) j e) ≤ Direction.count b l + Direction.count b r :=
          Nat.le_of_mul_le_mul_right (((Nat.le_div_iff_mul_le p).mp le_rfl).trans bound) p
        refine enlarge child p (fix_le b (fits i) j e) ?_ floor_bound
        intro m
        by_cases h : m = i
        · subst m; simp [weights,fix,Nat.mul_comm]
        · simp only [weights,fix,update_of_ne h]
          exact Nat.mul_le_mul_left _ (fix_le b (fits i) j e)
      rw [Direction.count]
      have pos := (Direction.positive (b := b) (fits i)).mpr (can i)
      rcases Reserve.select (Direction.count b l) (Direction.count b r) _ _ (pos.trans_le sum) with h|h
      · exact use false h.1 ((Nat.mul_le_mul_left _ sum).trans h.2)
      · exact use true h.1 ((Nat.mul_le_mul_left _ sum).trans h.2)

end CubeTree.Port
