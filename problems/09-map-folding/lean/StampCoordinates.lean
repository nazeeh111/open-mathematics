import ProgramEncoding

namespace ThreeRows.Encoding
open Stamps Transmission

variable {t l : Nat} {a : Rows t} {b : Rows l}
    {R center : Nat} {r : Rank}

/-- A flat ordering and its two local coordinate systems. -/
structure Coordinates (r : Rank) (R center : Nat) (a : Rows t) (b : Rows l) : Prop where
  variableRank : ∀ i x, x < 10 → r (V i x) = a i x
  clauseRank : ∀ j y, y < 14 → r (C t j y) = R - b j y
  dummy : r (z t) = center

def flatten (R center : Nat) (a : Rows t) (b : Rows l) : Rank := fun x =>
  if hi : x < z t then a ⟨x/10,by unfold z at hi; omega⟩ (x%10)
  else if x = z t then center
  else if hj : z t < x ∧ x < total t l then
    R - b ⟨(x-z t-1)/14,by unfold z total at *; omega⟩ ((x-z t-1)%14)
  else 0

theorem flattened (R center : Nat) (a : Rows t) (b : Rows l) :
    Coordinates (flatten R center a b) R center a b := by
  constructor
  · intro i x hx
    unfold flatten
    rw [dif_pos (vbound i hx)]
    congr 1
    · apply Fin.ext; simp only [V]; omega
    · unfold V; omega
  · intro j y hy
    have d := cbound t j hy
    unfold flatten
    rw [dif_neg (by omega),if_neg (by omega),dif_pos d]
    congr 1
    congr 1
    · apply Fin.ext; simp only [C]; omega
    · unfold C; omega
  · simp [flatten]

def strand (t : Nat) (r : Rank) (i : Nat) :=
  direct (r i) (r (i+1)) (i%2) (east t i)

theorem variable_step (map : Coordinates r R center a b) (i : Fin t) {x : Nat} (hx : x < 9) :
    strand t r (V i x) = image (a i) (step 2 x) := by
  have sm : x < 10 := by omega
  have p : V i x + 1 = V i (x+1) := by unfold V; omega
  have side : V i x % 2 = x%2 := by unfold V; omega
  have dir : east t (V i x) = sign 2 x := by
    unfold east
    rw [if_pos (vbound i sm), show V i x % 10 = x by unfold V; omega,if_neg (by omega)]
  unfold strand
  rw [dir,p,side,map.variableRank _ _ sm,map.variableRank _ _ (by omega)]
  unfold step
  cases sign 2 x <;> rfl

theorem clause_step (map : Coordinates r R center a b) (j : Fin l) {x : Nat} (hx : x < 13) :
    strand t r (C t j x) = mirror R (image (b j) (step 3 x)) := by
  have sm : x < 14 := by omega
  have p : C t j x + 1 = C t j (x+1) := by unfold C; omega
  have side : C t j x % 2 = 1-x%2 := by unfold C z; omega
  have dir : east t (C t j x) = !(sign 3 x) := by
    have gt := (cbound t j sm).1
    unfold east
    rw [if_neg (by omega),if_neg (by omega)]
    have eq : (C t j x - z t - 1)%14 = x := by unfold C; omega
    simp only [eq, if_neg (show x ≠ 13 by omega)]
  unfold strand
  rw [dir,p,side,map.clauseRank _ _ sm,map.clauseRank _ _ (by omega)]
  unfold step
  cases sign 3 x <;> rfl

theorem variable_join (map : Coordinates r R center a b) (i : Fin t) :
    Segment R center a b (strand t r (V i 9)) := by
  have side : V i 9 % 2 = 1 := by unfold V; omega
  have dir : east t (V i 9) = decide (V i 9+1 < z t) := by
    unfold east
    rw [if_pos (vbound i (by decide)),if_pos (by unfold V; omega)]
  unfold strand
  rw [dir,side,map.variableRank _ _ (by decide)]
  by_cases last : i.val+1 = t
  · have eq : V i 9+1 = z t := by unfold V z; omega
    rw [eq,map.dummy,decide_eq_false (Nat.lt_irrefl _)]
    exact .left i last
  · let j : Fin t := ⟨i.val+1, by omega⟩
    have eq : V i 9+1 = V j 0 := by unfold V; dsimp [j]; omega
    rw [eq,map.variableRank _ _ (by decide),decide_eq_true (vbound j (by decide))]
    exact .inner (.var (.bridge i j rfl))

theorem clause_join (map : Coordinates r R center a b) (j : Fin l)
    (notlast : C t j 13+1 < total t l) :
    Segment R center a b (strand t r (C t j 13)) := by
  have side : C t j 13 % 2 = 0 := by unfold C z; omega
  have dir : east t (C t j 13) = false := by
    have gt := (cbound t j (x := 13) (by decide)).1
    unfold east
    rw [if_neg (by omega),if_neg (by omega)]
    have eq : (C t j 13-z t-1)%14 = 13 := by unfold C; omega
    simp [eq]
  let k : Fin l := ⟨j.val+1,by unfold C z total at notlast; omega⟩
  have eq : C t j 13+1 = C t k 0 := by unfold C; dsimp [k]; omega
  unfold strand
  rw [dir,side,eq,map.clauseRank _ _ (by decide),map.clauseRank _ _ (by decide)]
  exact .inner (.clause (.bridge j k rfl))

theorem covers (map : Coordinates r R center a b) {i} (hi : i+1 < total t l) :
    Segment R center a b (strand t r i) := by
  rcases partition (i := i) (t := t) (l := l) (by omega) with eq|⟨j,x,hx,eq⟩|⟨j,x,hx,eq⟩
  · subst i
    have pos : 0 < l := by unfold total z at hi; omega
    let j : Fin l := ⟨0,pos⟩
    have eq : z t + 1 = C t j 0 := by simp [C,j]
    unfold strand
    rw [eq,map.dummy,map.clauseRank _ _ (by decide),show z t % 2 = 0 by unfold z; omega,
        show east t (z t) = true by simp [east]]
    exact .right j rfl
  · subst i
    by_cases last : x = 9
    · subst x; exact variable_join map j
    rw [variable_step map j (by omega)]
    apply Segment.inner
    apply Interior.var
    apply Link.inner
    rw [complete_edges (.inl rfl)]
    exact List.mem_map.mpr ⟨x,List.mem_range.mpr (by unfold count; omega),rfl⟩
  · subst i
    by_cases last : x = 13
    · subst x; exact clause_join map j hi
    rw [clause_step map j (by omega)]
    apply Segment.inner
    apply Interior.clause
    apply Link.inner
    rw [complete_edges (.inr rfl)]
    exact List.mem_map.mpr ⟨x,List.mem_range.mpr (by unfold count; omega),rfl⟩

end ThreeRows.Encoding
