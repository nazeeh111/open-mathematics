import SlotKeys

/-!
Reduce comparisons inside an arbitrary slot to two-pass comparisons.
Normalization keeps which of the two ranks is the smaller, including
the case that both endpoints come from the same pass.
-/

namespace ThreeRows.Lift
open Piece

theorem pack_lt {M i j a b : Nat} (hi : i < M) (hj : j < M) :
    a*M+i < b*M+j ↔ a < b ∨ (a = b ∧ i < j) := by
  have sep {x y : Nat} (h : x < y) : x*M + M ≤ y*M := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  rcases Nat.lt_trichotomy a b with h|h|h
  · have := sep h; omega
  · subst b; omega
  · have := sep h; omega

theorem packed {cap i : Nat} {s : Shape} {a : Key} (hi : i < cap)
    (base : a.1 < 84) (sub : a.2 < 3) : encode s cap i a < 252 * cap := by
  have h : (a.1+1)*cap ≤ 84*cap := Nat.mul_le_mul_right _ base
  rw [Nat.succ_mul] at h
  simp only [encode]
  split <;> omega

theorem encode_lt (s : Shape) {cap i j : Nat} {a b : Key}
    (hi : i < cap) (hj : j < cap) (hs : a.2 < 3) (ht : b.2 < 3) :
    encode s cap i a < encode s cap j b ↔
    a.1 < b.1 ∨ (a.1 = b.1 ∧
      ((if phase s a.1 == 0 then i < j else j < i) ∨ (i = j ∧ a.2 < b.2))) := by
  simp only [encode]
  rw [pack_lt hs ht]
  have hi' : (if phase s a.1 == 0 then i else cap - 1 - i) < cap := by split <;> omega
  have hj' : (if phase s b.1 == 0 then j else cap - 1 - j) < cap := by split <;> omega
  have lt := pack_lt (a := a.1) (b := b.1) hi' hj'
  have gt := pack_lt (a := b.1) (b := a.1) hj' hi'
  by_cases eq : a.1 = b.1
  · rw [eq] at *
    split <;> omega
  · omega

def smallRank (i j : Nat) := if i ≤ j then 0 else 1

theorem small_lt (i j : Nat) : smallRank i j < 2 := by
  unfold smallRank; split <;> decide

theorem order_lt (i j : Nat) : smallRank i j < smallRank j i ↔ i < j := by
  unfold smallRank; split <;> split <;> omega

theorem order_eq (i j : Nat) : smallRank i j = smallRank j i ↔ i = j := by
  unfold smallRank; split <;> split <;> omega

variable {p q : Piece} {i j cap : Nat}

theorem placed_lt (same : shape p = shape q) (hi : i < cap) (hj : j < cap)
    {x y : Nat} (hx : x < 3*width p) (hy : y < 3*width q) :
    place p cap i x < place q cap j y ↔
    place p 2 (smallRank i j) x < place q 2 (smallRank j i) y := by
  have a := ((within p).1 x hx).2
  have b := ((within q).1 y hy).2
  unfold place
  rw [same, encode_lt _ hi hj a b, encode_lt _ (small_lt i j) (small_lt j i) a b,
      order_lt, order_lt, order_eq]

theorem within_one (hi : i < cap) (j : Nat)
    {x y : Nat} (hx : x < 3*width p) (hy : y < 3*width p) :
    place p cap i x < place p cap i y ↔
    place p 2 (smallRank i j) x < place p 2 (smallRank i j) y := by
  have a := ((within p).1 x hx).2
  have b := ((within p).1 y hy).2
  unfold place
  rw [encode_lt _ hi hi a b, encode_lt _ (small_lt i j) (small_lt i j) a b]
  simp

theorem row_lt (d : Bool) (u v i j : Nat) :
    earlier d u (smallRank i j) v (smallRank j i) ↔ earlier d u i v j := by
  simp only [earlier, order_lt]

def PairChecks := ∀ p q : Piece, ∀ i < 2, ∀ j < 2,
    Permitted p q i j → Small p q i j

theorem adequate (check : PairChecks) (perm : Permitted p q i j)
    (hi : i < cap) (hj : j < cap) :
    Adequate p q i j (place p cap i) (place q cap j) := by
  have allowed : Permitted p q (smallRank i j) (smallRank j i) := by
    simpa only [Permitted, order_eq, order_lt] using perm
  obtain ⟨inj,dir,page,port,orders⟩ := check p q _ (small_lt i j) _ (small_lt j i) allowed
  have xy := @placed_lt p q i j cap perm.1 hi hj
  have yx := @placed_lt q p j i cap perm.1.symm hj hi
  have bd := (within p).2.1
  have bd' := (within q).2.1
  have end₁ := (within p).2.2
  have end₂ := (within q).2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx y hy eq
    have u := xy hx hy
    have v := yx hy hx
    have w := inj x hx y hy (by omega)
    exact ⟨(order_eq _ _).mp w.1,w.2⟩
  · intro e he
    exact (within_one hi j (bd e he).1 (bd e he).2).mpr (dir e he)
  · intro e he f hf hp
    rw [xy (bd e he).1 (bd' f hf).1, yx (bd' f hf).1 (bd e he).2,
        xy (bd e he).2 (bd' f hf).2]
    exact page e he f hf hp
  · intro e he r hr
    rw [yx (end₂ r hr).1 (bd e he).1, xy (bd e he).2 (end₂ r hr).1,
        yx (end₂ r hr).2 (bd e he).1, xy (bd e he).2 (end₂ r hr).2]
    exact port e he r hr
  · intro r hr t ht
    rw [xy (end₁ r hr).1 (end₂ t ht).1, xy (end₁ r hr).2 (end₂ t ht).2,
        xy (end₁ r hr).1 (end₂ t ht).2]
    simpa only [row_lt] using orders r hr t ht

end ThreeRows.Lift
