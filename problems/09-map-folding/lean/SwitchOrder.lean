import Switch
import Ports

/-! Nonalternation after the local interchange of the two ranks. -/
namespace ThreeRows.Switch
open Stamps Encoding Ports

variable {t l : Nat} {s : Fin t → Bool} {r : Rank}
    {i j x y z : Nat}

structure Ready (s : Fin t → Bool) (l : Nat) (r : Rank) : Prop where
  inj : ∀ x y, x < total t l → y < total t l → x ≠ y → r x ≠ r y
  run : ∀ a, s a → r (V a 9) < r (V a 6) ∧ r (V a 6) + 1 = r (V a 7) ∧
    r (V a 7) + 1 = r (V a 8) ∧ r (V a 8) + 1 = r (V a 5)

def Near (s : Fin t → Bool) (i : Nat) :=
  ∃ a, s a = true ∧ V a 5 ≤ i ∧ i ≤ V a 7

def New (s : Fin t → Bool) (r : Rank) : Rank := fun i => r (swap s i)

theorem Ready.unique (h : Ready s l r) (hx : x < total t l)
    (hy : y < total t l) (ne : x ≠ y) : New s r x ≠ New s r y := by
  apply h.inj _ _ (within s hx) (within s hy)
  intro eq
  exact ne (by rw [← involution s x, eq, involution])

theorem Ready.close (h : Ready s l r) (p : Near s i) :
    New s r (i+1) + 1 = New s r i := by
  obtain ⟨a,on,lo,hi⟩ := p
  have sp := h.run a on
  have cases : i = V a 5 ∨ i = V a 6 ∨ i = V a 7 := by unfold V at *; omega
  rcases cases with rfl|rfl|rfl
  · rw [show V a 5+1 = V a 6 from rfl]
    simp [New,swapped s a on (k := 5) (by decide),swapped s a on (k := 6) (by decide)]
    exact sp.2.2.2
  · rw [show V a 6+1 = V a 7 from rfl]
    simp [New,swapped s a on (k := 6) (by decide),swapped s a on (k := 7) (by decide)]
    exact sp.2.2.1
  · rw [show V a 7+1 = V a 8 from rfl]
    simp [New,swapped s a on (k := 7) (by decide),swapped s a on (k := 8) (by decide)]
    exact sp.2.1

theorem far (p : ¬ Near s j) (a : Fin t) (on : s a)
    (d : j ≠ V a 8) (hy : j ≤ y ∧ y ≤ j+1) (hz : z = y ∨ z = swap s y) :
    z < V a 6 ∨ V a 8 < z := by
  have outside : y < V a 6 ∨ V a 8 < y := by
    have no : ¬ (V a 5 ≤ j ∧ j ≤ V a 7) := fun e => p ⟨a,on,e⟩
    unfold V at *
    omega
  rcases hz with rfl|rfl
  · exact outside
  rcases moved s y with u|⟨b,_,pairs⟩
  · rwa [u]
  · unfold V at *
    omega

theorem Ready.one (h : Ready s l r) (p : ¬ Near s i) (q : ¬ Near s j)
    (d : i ≠ j) (hx : i ≤ x ∧ x ≤ i+1) (hy : j ≤ y ∧ y ≤ j+1)
    (hz : z = y ∨ z = swap s y) (bound : z < total t l) :
    (r (swap s x) < r z ↔ r x < r z) ∧ (r z < r (swap s x) ↔ r z < r x) := by
  rcases moved s x with u | ⟨a,on,pair⟩
  · simp [u]
  have m : ¬ (V a 5 ≤ i ∧ i ≤ V a 7) := fun b => p ⟨a,on,b⟩
  have e : i = V a 8 ∧ x = V a 8 ∧ swap s x = V a 6 := by
    unfold V at *
    omega
  have out := far q a on (e.1 ▸ Ne.symm d) hy hz
  have avoid (k : Nat) (hk : 6 ≤ k ∧ k ≤ 8) : r z ≠ r (V a k) := by
    apply h.inj _ _ bound
    · unfold total V; omega
    · unfold V at *; omega
  have a6 := avoid 6 (by decide)
  have a7 := avoid 7 (by decide)
  have a8 := avoid 8 (by decide)
  have chain := h.run a on
  rw [e.2.2,e.2.1]
  omega

theorem Ready.two (h : Ready s l r) (p : ¬ Near s i) (q : ¬ Near s j)
    (d : i ≠ j) (hi : i+1 < total t l) (hj : j+1 < total t l)
    (hx : i ≤ x ∧ x ≤ i+1) (hy : j ≤ y ∧ y ≤ j+1) :
    decide (New s r x < New s r y) = decide (r x < r y) := by
  have a := h.one p q d hx hy (Or.inr rfl) (within s (by omega))
  have b := h.one q p d.symm hy hx (Or.inl rfl) (by omega)
  simp only [New,a.1,b.2]

theorem Ready.noncrossing (h : Ready s l r) (hi : i+1 < total t l)
    (hj : j+1 < total t l) (d : i ≠ j) (side : i%2 = j%2)
    (ok : EvenPair (r i,r (i+1)) (r j,r (j+1))) :
    EvenPair (New s r i,New s r (i+1)) (New s r j,New s r (j+1)) := by
  have unequal (x y : Nat) (hx : i ≤ x ∧ x ≤ i+1) (hy : j ≤ y ∧ y ≤ j+1) :
      New s r x ≠ New s r y := h.unique (by omega) (by omega) (by omega)
  have a := unequal i j (by omega) (by omega)
  have b := unequal i (j+1) (by omega) (by omega)
  have c := unequal (i+1) j (by omega) (by omega)
  have g := unequal (i+1) (j+1) (by omega) (by omega)
  by_cases p : Near s i
  · have step := h.close p
    have x : New s r i < New s r j ↔ New s r (i+1) < New s r j := by omega
    have y : New s r i < New s r (j+1) ↔ New s r (i+1) < New s r (j+1) := by omega
    simp [EvenPair,mix,parity,x,y]
  by_cases q : Near s j
  · have step := h.close q
    have x : New s r i < New s r j ↔ New s r i < New s r (j+1) := by omega
    have y : New s r (i+1) < New s r j ↔ New s r (i+1) < New s r (j+1) := by omega
    simp [EvenPair,mix,parity,x,y]
  have move (x y : Nat) := h.two (x := x) (y := y) p q d hi hj
  simp only [EvenPair,mix,parity] at ok ⊢
  rw [move (i) (j) (by omega) (by omega),
    move (i) (j+1) (by omega) (by omega),
    move (i+1) (j) (by omega) (by omega),
    move (i+1) (j+1) (by omega) (by omega)]
  exact ok

end ThreeRows.Switch
