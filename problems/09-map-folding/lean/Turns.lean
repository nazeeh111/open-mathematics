import SlotCross

/-! The physical joins inside the two exterior columns realize the
alternating matching pages of the strip. -/

namespace ThreeRows.Lift
open Transmission Ports Shape

variable {f : Program} {r : Rank} {w : Stack} {i j t u : Nat}

abbrev L (f : Program) (i t : Nat) :=
  endCell f (i%2 == 1) (lowPass f i t) t
abbrev U (f : Program) (i t : Nat) :=
  endCell f (i%2 == 1) (highPass f i t) t

private theorem flip_first {a b c d} (h : EvenPair (a,b) (c,d)) :
    EvenPair (b,a) (c,d) := by
  simp only [EvenPair,mix,parity,Bool.xor_false] at *
  rw [Bool.xor_comm]
  exact h

private theorem flip_last {a b c d} (h : EvenPair (a,b) (c,d)) :
    EvenPair (a,b) (d,c) := by
  simp only [EvenPair,mix,parity,Bool.xor_false] at *
  rw [Bool.xor_comm (decide (a < d)), Bool.xor_comm (decide (b < d))]
  exact h

private theorem ordered_apart {a b c d} (h : EvenPair (a,b) (c,d)) :
    Apart a b c d := by
  constructor
  · rintro ⟨ac,cb,bd⟩
    have no := (even_iff (a := a) (b := b) (c := c) (d := d)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp h
    exact no.1 ⟨ac,cb,bd⟩
  · rintro ⟨ca,ad,db⟩
    have no := (even_iff (a := a) (b := b) (c := c) (d := d)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp h
    exact no.2 ⟨ca,ad,db⟩

private theorem turn_is_pair (f : Program) (w : Stack) (i t : Nat) :
    let left := i%2 == 1
    let x := w (endCell f left i t)
    let y := w (endCell f left (i+1) t)
    (w (L f i t),w (U f i t)) = (x,y) ∨ (w (L f i t),w (U f i t)) = (y,x) := by
  dsimp only [L,U,lowPass,highPass,Program.src,Program.dst]
  split <;> split <;> simp

private theorem flip_all (a b c d z : Bool) :
    (((a ^^ z) ^^ (b ^^ z)) ^^ ((c ^^ z) ^^ (d ^^ z))) = ((a ^^ b) ^^ (c ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases z <;> rfl

variable (h : Placed f r w) (p : FeasibleReading f r)

include h p in
private theorem same_row (left : Bool) (hi : i < f.p) (hj : j < f.p)
    (ne : i ≠ j) (ht : t < 3) :
    decide (w (endCell f left i t) < w (endCell f left j t)) =
      (decide (r i < r j) ^^ mirrorRow left t) := by
  have diff := p.distinct _ _ hi hj ne
  have iff' := h.end_order left hi hj ht ht
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, iff']
  cases left <;> by_cases m : t%2 = 0 <;> by_cases n : t%2 = 1 <;>
    simp [earlier,mirrorRow,m,n] <;> omega

include h p in
private theorem raw_end_pair (hi : i+1 < f.p) (hj : j+1 < f.p) (d : i ≠ j)
    (eq : i%2 = j%2) (ht : t < 3) (left : Bool) :
    EvenPair (w (endCell f left i t),w (endCell f left (i+1) t))
      (w (endCell f left j t),w (endCell f left (j+1) t)) := by
  have old := p.pages i j hi hj d eq
  simp only [EvenPair,mix,parity,Bool.xor_false] at old ⊢
  rw [same_row h p left (i := i) (j := j) (by omega) (by omega) d ht,
      same_row h p left (i := i) (by omega) hj (by omega) ht,
      same_row h p left hi (j := j) (by omega) (by omega) ht,
      same_row h p left hi hj (by omega) ht,flip_all]
  exact old

include h p in
private theorem matching (hi : i+1 < f.p) (hj : j+1 < f.p)
    (eq : i%2 = j%2) (ht : t < 3) :
    Apart (w (L f i t)) (w (U f i t)) (w (L f j t)) (w (U f j t)) := by
  by_cases d : i = j
  · subst j; unfold Apart; omega
  have old := raw_end_pair h p hi hj d eq ht (i%2 == 1)
  have oi := turn_is_pair f w i t
  have oj := turn_is_pair f w j t
  dsimp only at oi oj
  rw [← eq] at oj
  apply ordered_apart
  rcases oi with a|a <;> rcases oj with b|b <;> rw [a,b]
  · exact old
  · exact flip_last old
  · exact flip_first old
  · exact flip_first (flip_last old)

include h in
private theorem different_rows (left : Bool)
    (hi : i+1 < f.p) (hj : j+1 < f.p) (ht : t < 3) (hu : u < 3) (ne : t ≠ u) :
    Apart (w (endCell f left (lowPass f i t) t)) (w (endCell f left (highPass f i t) t))
      (w (endCell f left (lowPass f j u) u)) (w (endCell f left (highPass f j u) u)) := by
  obtain ⟨i₁,i₂⟩ := pass_bounds f t hi
  obtain ⟨j₁,j₂⟩ := pass_bounds f u hj
  have a := h.end_order left i₁ j₁ ht hu
  have b := h.end_order left j₁ i₂ hu ht
  have c := h.end_order left j₁ i₁ hu ht
  have d := h.end_order left i₁ j₂ ht hu
  unfold Apart
  cases left <;> simp only [earlier,Bool.not_true,Bool.not_false,if_false,if_true,
    Bool.false_eq_true] at a b c d <;> omega

include h p in
theorem Placed.two_turns (hi : i+1 < f.p) (hj : j+1 < f.p) (ht : t < 3) (hu : u < 3) :
    Apart (w (L f i t)) (w (U f i t)) (w (L f j u)) (w (U f j u)) := by
  by_cases eq : i%2 = j%2
  · by_cases same : t = u
    · subst u; exact matching h p hi hj eq ht
    · unfold L U
      rw [eq]
      exact different_rows h _ hi hj ht hu same
  obtain ⟨i₁,i₂⟩ := pass_bounds f t hi
  obtain ⟨j₁,j₂⟩ := pass_bounds f u hj
  have ab := h.end_direction p hi ht
  have cd := h.end_direction p hj hu
  unfold L U Apart
  by_cases side : i%2 = 1
  · have other : j%2 = 0 := by omega
    have d := h.before_back (Nat.zero_le _) (Nat.le_refl _) i₂ j₁ ht hu
    simp [side,other,endCell] at ab cd ⊢
    omega
  · have a : i%2 = 0 := by omega
    have b : j%2 = 1 := by omega
    have d := h.before_back (Nat.zero_le _) (Nat.le_refl _) j₂ i₁ hu ht
    simp [a,b,endCell] at ab cd ⊢
    omega

end ThreeRows.Lift
