import PalletLoading

namespace PalletLoading

private def minorityCells : List (Int × Int) :=
  [(4, 0), (9, 0), (3, 1), (8, 1), (2, 2), (7, 2), (12, 2),
   (1, 3), (6, 3), (11, 3), (0, 4), (5, 4), (10, 4), (4, 5),
   (9, 5), (3, 6), (8, 6)]

private theorem minorityTable :
    ∀ (x : Fin 13) (y : Fin 7), ((x.val : Int) + y.val) % 5 = 4 →
      ((x.val : Int), (y.val : Int)) ∈ minorityCells := by decide

private theorem minorityMem {x y : Int} (hx0 : 0 ≤ x) (hx : x < 13)
    (hy0 : 0 ≤ y) (hy : y < 7) (hc : (x + y) % 5 = 4) :
    (x, y) ∈ minorityCells := by
  let a : Fin 13 := ⟨x.toNat, by omega⟩
  let b : Fin 7 := ⟨y.toNat, by omega⟩
  have ha : (a.val : Int) = x := by dsimp [a]; omega
  have hb : (b.val : Int) = y := by dsimp [b]; omega
  have ht := minorityTable a b
  rw [ha, hb] at ht
  exact ht hc

private theorem nodupOfFn {α : Type} {n : Nat} (f : Fin n → α)
    (h : ∀ i j, f i = f j → i = j) : (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      have hh := h i.succ 0 hi
      exact Fin.succ_ne_zero _ hh
    · apply ih
      intro i j hij
      exact Fin.succ_inj.mp (h i.succ j.succ hij)

private theorem nodupLengthLe {α : Type} [BEq α] [LawfulBEq α]
    (a b : List α) (hn : a.Nodup) (hs : ∀ x, x ∈ a → x ∈ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    have hxb := hs x (by simp)
    have ht : ∀ z, z ∈ xs → z ∈ b.erase x := by
      intro z hz
      have hzx : z ≠ x := by
        intro h
        subst z
        exact hx hz
      exact (List.mem_erase_of_ne hzx).mpr (hs z (by simp [hz]))
    have hl := ih (b.erase x) hxs ht
    rw [List.length_erase_of_mem hxb] at hl
    have hp : 0 < b.length := List.length_pos_of_mem hxb
    simp only [List.length_cons]
    omega

private def chosenCell (x y w k : Int) : Int × Int :=
  let t := (4 - x - y - k) % 5
  if w = 2 then (x + k, y + t) else (x + t, y + k)

private theorem chosenCell_spec {x y w h k : Int}
    (ho : (w = 2 ∧ h = 5) ∨ (w = 5 ∧ h = 2)) (hk0 : 0 ≤ k) (hk : k < 2) :
    let c := chosenCell x y w k
    x ≤ c.1 ∧ c.1 < x + w ∧ y ≤ c.2 ∧ c.2 < y + h ∧ (c.1 + c.2) % 5 = 4 := by
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [chosenCell] <;> omega

private theorem chosenCell_index {x y w k l : Int}
    (hc : chosenCell x y w k = chosenCell x y w l) : k = l := by
  by_cases hw : w = 2
  · have he := congrArg Prod.fst hc
    simp [chosenCell, hw] at he
    omega
  · have he := congrArg Prod.snd hc
    simp [chosenCell, hw] at he
    omega

/-- Each tile contains two cells of diagonal color four, and the pallet
contains only seventeen such cells. -/
theorem profile_gap_no_nine {w h x y : Fin 9 → Int}
    (orient : ∀ i, (w i = 2 ∧ h i = 5) ∨ (w i = 5 ∧ h i = 2))
    (fit : Fits id Int.add 13 7 w h x y) : False := by
  let tile (j : Fin 18) : Fin 9 := ⟨j.val / 2, by have := j.isLt; omega⟩
  let side (j : Fin 18) : Int := (j.val : Int) % 2
  let cell (j : Fin 18) := chosenCell (x (tile j)) (y (tile j)) (w (tile j)) (side j)
  have bounds (j : Fin 18) :
      x (tile j) ≤ (cell j).1 ∧ (cell j).1 < x (tile j) + w (tile j) ∧
      y (tile j) ≤ (cell j).2 ∧ (cell j).2 < y (tile j) + h (tile j) ∧
      ((cell j).1 + (cell j).2) % 5 = 4 :=
    chosenCell_spec (x := x (tile j)) (y := y (tile j)) (k := side j) (orient (tile j))
      (by dsimp [side]; omega) (by dsimp [side]; omega)
  have membership (j : Fin 18) : cell j ∈ minorityCells := by
    obtain ⟨hx, hx', hy, hy', hc⟩ := bounds j
    obtain ⟨h0x, h0y, h1x, h1y⟩ := fit.1 (tile j)
    dsimp [id, Int.add] at h0x h0y h1x h1y
    change ((cell j).1, (cell j).2) ∈ minorityCells
    exact minorityMem (by omega) (by omega) (by omega) (by omega) hc
  have injective : ∀ i j, cell i = cell j → i = j := by
    intro i j eq
    by_cases hij : tile i = tile j
    · have hs : side i = side j := by
        apply chosenCell_index (x := x (tile j)) (y := y (tile j)) (w := w (tile j))
        simpa only [cell, hij] using eq
      have ht := congrArg Fin.val hij
      apply Fin.ext
      dsimp [side] at hs
      dsimp [tile] at ht
      omega
    · obtain ⟨hix, hix', hiy, hiy', _⟩ := bounds i
      obtain ⟨hjx, hjx', hjy, hjy', _⟩ := bounds j
      have hex : (cell i).1 = (cell j).1 := congrArg Prod.fst eq
      have hey : (cell i).2 = (cell j).2 := congrArg Prod.snd eq
      have sep := fit.2 (tile i) (tile j) hij
      change x (tile i) + w (tile i) ≤ x (tile j) ∨
        x (tile j) + w (tile j) ≤ x (tile i) ∨
        y (tile i) + h (tile i) ≤ y (tile j) ∨
        y (tile j) + h (tile j) ≤ y (tile i) at sep
      rcases sep with hx | hx | hy | hy <;> omega
  have bound := nodupLengthLe (List.ofFn cell) minorityCells (nodupOfFn cell injective)
    (fun _ hm => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
      exact membership j)
  simp [minorityCells] at bound


/-- Six upright tiles fill the lower band and two rotated tiles fit above. -/
theorem profile_gap_eight_fits :
    ∃ w h x y : Fin 8 → Int,
      (∀ i, (w i = 2 ∧ h i = 5) ∨ (w i = 5 ∧ h i = 2)) ∧
      Fits id Int.add 13 7 w h x y := by
  let w (i : Fin 8) : Int := if i.val < 6 then 2 else 5
  let h (i : Fin 8) : Int := if i.val < 6 then 5 else 2
  let x (i : Fin 8) : Int := if i.val < 6 then 2 * i.val else 5 * ((i.val : Int) - 6)
  let y (i : Fin 8) : Int := if i.val < 6 then 0 else 5
  refine ⟨w, h, x, y, ?_, ?_⟩
  · decide +revert
  · change (∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + w i ≤ 13 ∧ y i + h i ≤ 7) ∧
      (∀ i j, i ≠ j →
        x i + w i ≤ x j ∨ x j + w j ≤ x i ∨
        y i + h i ≤ y j ∨ y j + h j ≤ y i)
    decide +revert

#print axioms profile_gap_eight_fits

#print axioms profile_gap_no_nine

end PalletLoading
