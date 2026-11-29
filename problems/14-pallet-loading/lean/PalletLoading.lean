import Std

namespace PalletLoading

/-- Integral side lengths and a prescribed orientation for each item. -/
def Fits {α : Type} [LE α] (ofInt : Int → α)
    (shift : α → Int → α) (L W : Int) {n : Nat}
    (width height : Fin n → Int) (x y : Fin n → α) : Prop :=
  (∀ i, ofInt 0 ≤ x i ∧ ofInt 0 ≤ y i ∧
    shift (x i) (width i) ≤ ofInt L ∧ shift (y i) (height i) ≤ ofInt W) ∧
  (∀ i j, i ≠ j →
    shift (x i) (width i) ≤ x j ∨ shift (x j) (width j) ≤ x i ∨
    shift (y i) (height i) ≤ y j ∨ shift (y j) (height j) ≤ y i)

/-- An order-preserving map that respects integers and integer translations
sends a packing to a packing, retaining each item's orientation. -/
theorem Fits.map {α β : Type} [LE α] [LE β]
    {a : Int → α} {b : Int → β} {s : α → Int → α} {t : β → Int → β}
    {L W : Int} {n : Nat} {width height : Fin n → Int} {x y : Fin n → α}
    (h : Fits a s L W width height x y) (f : α → β)
    (mono : ∀ {u v}, u ≤ v → f u ≤ f v)
    (integers : ∀ k, f (a k) = b k)
    (translate : ∀ u k, f (s u k) = t (f u) k) :
    Fits b t L W width height (fun i => f (x i)) (fun i => f (y i)) := by
  have lower (z : α) (hz : a 0 ≤ z) : b 0 ≤ f z := by
    simpa only [integers] using mono hz
  have upper (z : α) (k m : Int) (hz : s z k ≤ a m) : t (f z) k ≤ b m := by
    simpa only [translate, integers] using mono hz
  have sep (z q : α) (k : Int) (hz : s z k ≤ q) : t (f z) k ≤ f q := by
    simpa only [translate] using mono hz
  constructor
  · intro i
    obtain ⟨hx, hy, hL, hW⟩ := h.1 i
    exact ⟨lower _ hx, lower _ hy, upper _ _ _ hL, upper _ _ _ hW⟩
  · intro i j hij
    rcases h.2 i j hij with hij | hji | hij | hji
    · exact Or.inl (sep _ _ _ hij)
    · exact Or.inr (Or.inl (sep _ _ _ hji))
    · exact Or.inr (Or.inr (Or.inl (sep _ _ _ hij)))
    · exact Or.inr (Or.inr (Or.inr (sep _ _ _ hji)))

/-- Discretization for any coordinate type with integer embedding and floor.
For real coordinates take integer translation for `shift` and ordinary floor
for `floor`. The item index and both side lengths are identical in both models. -/
theorem packing_iff_integer {α : Type} [LE α] (ofInt : Int → α)
    (shift : α → Int → α) (floor : α → Int)
    (floor_mono : ∀ {u v}, u ≤ v → floor u ≤ floor v)
    (floor_int : ∀ k, floor (ofInt k) = k)
    (floor_shift : ∀ u k, floor (shift u k) = floor u + k)
    (ofInt_mono : ∀ {u v}, u ≤ v → ofInt u ≤ ofInt v)
    (ofInt_shift : ∀ u k, ofInt (u + k) = shift (ofInt u) k)
    (L W : Int) {n : Nat} (width height : Fin n → Int) :
    (∃ x y, Fits ofInt shift L W width height x y) ↔
    (∃ x y, Fits id Int.add L W width height x y) := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨_, _, h.map floor floor_mono floor_int floor_shift⟩
  · rintro ⟨x, y, h⟩
    exact ⟨_, _, h.map ofInt ofInt_mono (fun _ => rfl) ofInt_shift⟩

/-- In the thin regime, items whose heights sum to more than the
pallet height must be horizontally separated. -/
theorem integer_horizontal_separation {L W : Int} {n : Nat}
    {width height x y : Fin n → Int}
    (h : Fits id Int.add L W width height x y)
    {i j : Fin n} (hne : i ≠ j) (hthin : W < height i + height j) :
    x i + width i ≤ x j ∨ x j + width j ≤ x i := by
  obtain ⟨_, hyi, _, hWi⟩ := h.1 i
  obtain ⟨_, hyj, _, hWj⟩ := h.1 j
  rcases h.2 i j hne with hxi | hxj | hyij | hyji
  · exact Or.inl hxi
  · exact Or.inr hxj
  · change 0 ≤ y i at hyi
    change y j + height j ≤ W at hWj
    change y i + height i ≤ y j at hyij
    omega
  · change 0 ≤ y j at hyj
    change y i + height i ≤ W at hWi
    change y j + height j ≤ y i at hyji
    omega

#print axioms packing_iff_integer
#print axioms integer_horizontal_separation

end PalletLoading
