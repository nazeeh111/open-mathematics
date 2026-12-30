import ReverseSigns

/-! An interval between available lower cuts. Equal constants on the two
cuts activate the section with the other sign. A drop of one activates
it with its original sign. The bounds concern only retained indices. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {a₀ a₁ : Int} {l v : List Nat}

/-- The block has steps i through j and columns i through j+1. -/
structure LowerBlock (r : Road) (i j : Nat) (a₀ a₁ : Int) : Prop where
  order : i ≤ j
  bound : j < r.len
  first : r.straight i
  last : r.straight j
  left : ∀ k, i≤k → k≤j → r.straight k → r.lowerAt i k = a₀
  right : ∀ k, i≤k → k≤j → r.straight k → r.lowerAt (j+1) k = a₁

theorem LowerBlock.upper (b : r.LowerBlock i j a₀ a₁)
    (x : i≤k) (y : k≤j) (u : r.straight k) :
    r.wind i k = a₀ ∧ r.wind (j+1) k = a₁+1 := by
  have l := b.left k x y u
  have t := b.right k x y u
  rw [lowerAt,if_neg (by omega)] at l
  rw [lowerAt,if_pos (by omega)] at t
  omega

theorem LowerBlock.prefix (b : r.LowerBlock i j a₀ a₁) (a : r.Active)
    (x : k < (r.sectionAt i (j+1)).len) (s : (r.sectionAt i (j+1)).straight k) :
    (r.sectionAt i (j+1)).level k =
    (r.sectionAt i (j+1)).base k -
      2*((r.sectionAt i (j+1)).paint k * total ((r.sectionAt i (j+1)).signal k) k) := by
  rw [section_size] at x
  have l := b.order
  have f := b.bound
  have p : r.straight (i+k) := s
  have a₁ := (a _ (by omega : i+k<r.len) p).1
  have a₂ := (a i (by omega) b.first).1
  have d := (b.upper (Nat.le_add_right i k) (by omega) p).1
  have e := (b.upper (Nat.le_refl i) l b.first).1
  rw [wind,crossing,if_neg (by omega)] at d
  rw [wind,crossing,if_neg (by omega)] at e
  rw [r.total_rest i k k,Int.mul_add] at a₁
  rw [level, sectionAt, front_letters]
  change r.base (i+0) + turn ((r.rest i).letters 0 k) =
    r.base (i+k) - 2*(r.paint (i+k) * total ((r.rest i).signal k) k)
  rw [Nat.add_zero]
  have h := r.rest_level i k
  omega

theorem LowerBlock.total_difference (b : r.LowerBlock i j a₀ a₁) (a : r.Active)
    (x : k < (r.sectionAt i (j+1)).len) (s : (r.sectionAt i (j+1)).straight k) :
    r.paint (i+k) * (total ((r.sectionAt i (j+1)).signal k)
      (r.sectionAt i (j+1)).len - (if r.dir (i+k) then -r.weight (i+k) else 0)) =
      a₁+1-a₀ := by
  rw [section_size] at x ⊢
  have f := b.bound
  have p : r.straight (i+k) := s
  obtain ⟨d,e⟩ := b.upper (Nat.le_add_right i k) (by omega) p
  rw [wind,crossing,if_neg (by omega)] at d
  rw [wind,crossing,if_pos (by omega)] at e
  have t := r.total_rest i k (j+1-i)
  rw [Nat.add_sub_of_le (by omega : i≤j+1)] at t
  rw [t,(a (i+k) (by omega) p).2,Int.add_sub_assoc,Int.mul_add] at e
  change r.paint (i+k) * (total ((r.rest i).signal k) (j+1-i) - _) = _
  omega

theorem LowerBlock.standard (b : r.LowerBlock i j a₀ (a₀-1)) (a : r.Active) :
    (r.sectionAt i (j+1)).Active := by
  intro k x s
  refine ⟨b.prefix a x s,?_⟩
  have h := b.total_difference a x s
  have w : r.paint (i+k) = 1 ∨ r.paint (i+k) = -1 := by
    unfold paint orientWall
    split <;> split <;> decide
  change total ((r.sectionAt i (j+1)).signal k) (r.sectionAt i (j+1)).len =
    if r.dir (i+k) then -r.weight (i+k) else 0
  rcases w with p|p <;> simp only [p, Int.one_mul, Int.neg_mul] at h <;> omega

theorem LowerBlock.switched (b : r.LowerBlock i j a₀ a₀) (a : r.Active) :
    (r.sectionAt i (j+1)).otherSign.Active := by
  let q := r.sectionAt i (j+1)
  intro k x s
  have t := (other_straight q k).mp s
  have m := b.prefix a x t
  have h := b.total_difference a x t
  constructor
  · rw [other_level,other_base,other_total]
    change 1 - q.level k = 1 - q.base k - 2*(q.paint k * -total (q.signal k) k)
    rw [Int.mul_neg]
    unfold q
    omega
  change total (q.otherSign.signal k) q.len =
    (if (!r.dir (i+k)) then -q.otherSign.weight k else 0)
  rw [other_total, other_weight]
  change -total ((r.sectionAt i (j+1)).signal k) (r.sectionAt i (j+1)).len =
    (if (!r.dir (i+k)) then -(-r.weight (i+k)) else 0)
  have w : r.paint (i+k) = 1 ∨ r.paint (i+k) = -1 := by
    unfold paint orientWall
    split <;> split <;> decide
  rw [weight_eq] at h ⊢
  rcases w with p|p <;> cases v : r.dir (i+k) <;>
    simp only [p,v,if_true,if_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      Int.one_mul, Int.neg_mul] at h ⊢ <;> omega

#print axioms LowerBlock.switched
#print axioms LowerBlock.standard
end Morgan.Bank.Road
