import StampTemplates

/-!
Concatenate low parts in block order, then high parts in reverse block
order. Ranks occupy disjoint ranges of length 20. The same construction
will be used twice, the second time with reflected ranks and pages.
-/

namespace ThreeRows.Stamps

abbrev Rows (n : Nat) := Fin n → Rank

variable {k n D : Nat} {r : Rows n}

def Low (i : Fin n) (x : Nat) := 20*i.val < x ∧ x ≤ 20*i.val + 20
def High (D : Nat) (i : Fin n) (x : Nat) :=
  D + 20*(n-1-i.val) < x ∧ x ≤ D + 20*(n-1-i.val) + 20

def pack (k D : Nat) (b : Rows n) : Rows n := fun i a =>
  if b i a < count k - 4 then 20*i.val + b i a + 1
  else D + 20*(n-1-i.val) + b i a + 1

structure Bank (k D : Nat) (r : Rows n) : Prop where
  size : 2 ≤ k ∧ k ≤ 3
  room : 20*n ≤ D
  localOK : ∀ i, Local k (r i)
  first : ∀ i, r i 0 = 20*i.val + 1
  last : ∀ i, Low i (r i (count k - 1))
  ranges : ∀ i j, j < count k → Low i (r i j) ∨ High D i (r i j)
  one : ∀ i e, e ∈ arrows k → e.page = 1 →
    (Low i (r i e.a) ∧ Low i (r i e.b) ∧
      (r i e.b < r i (count k - 1) ∨ r i (count k - 1) < r i e.a)) ∨
    (High D i (r i e.a) ∧ High D i (r i e.b))

theorem fits_local (good : 2 ≤ k ∧ k ≤ 3) {u v : Rank}
    (ok : Local k u) (pres : ∀ x < count k, ∀ y < count k, u x < u y ↔ v x < v y) :
    Local k v := by
  have bd := edge_bounds k (by omega) good.1
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro i hi j hj eq
    have p := pres i hi j hj
    have q := pres j hj i hi
    exact ok.1 _ hi _ hj (by omega)
  · intro e he
    exact (pres _ (bd e he).1 _ (bd e he).2.1).mp (ok.2.1.1 e he)
  · intro e he f hf hp bad
    have be := bd e he
    have bf := bd f hf
    exact ok.2.1.2 e he f hf hp
      ⟨(pres _ be.1 _ bf.1).mpr bad.1, (pres _ bf.1 _ be.2.1).mpr bad.2.1,
        (pres _ be.2.1 _ bf.2.1).mpr bad.2.2⟩
  · intro i hi h
    exact (pres 0 (by omega) _ hi).mp (ok.2.2 i hi h)

theorem packed_bank (good : 2 ≤ k ∧ k ≤ 3) (room : 20*n ≤ D)
    {b : Rows n} {s : Fin n → Nat} (tpl : ∀ i, Template k (s i) (b i)) :
    Bank k D (pack k D b) := by
  have m : 0 < count k ∧ count k ≤ 14 ∧ 4 < count k := by unfold count; omega
  have pres (i : Fin n) (x : Nat) (hx : x < count k) (y : Nat) (hy : y < count k) :
      b i x < b i y ↔ pack k D b i x < pack k D b i y := by
    have bx := (tpl i).2.1 x hx
    have by' := (tpl i).2.1 y hy
    unfold pack
    split <;> split <;> omega
  have low (i : Fin n) (x : Nat) (hx : b i x < count k - 4) : Low i (pack k D b i x) := by
    unfold Low pack
    rw [if_pos hx]
    omega
  have high (i : Fin n) (x : Nat) (hx : x < count k) (hh : ¬ b i x < count k - 4) :
      High D i (pack k D b i x) := by
    have bx := (tpl i).2.1 x hx
    unfold High pack
    rw [if_neg hh]
    omega
  refine ⟨good, room, fun i => fits_local good (tpl i).1 (pres i), ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [pack, (tpl i).2.2.1]
    split <;> omega
  · exact fun i => low i _ (tpl i).2.2.2.1
  · intro i x hx
    by_cases h : b i x < count k - 4
    · exact .inl (low i x h)
    · exact .inr (high i x hx h)
  · intro i e he hp
    obtain ⟨before, exposed⟩ := (tpl i).2.2.2.2.2.2 e he hp
    have bd := edge_bounds k (by omega) good.1 e he
    by_cases h : b i e.a < count k - 4
    · refine .inl ⟨low i _ h, low i _ (before.mp h), ?_⟩
      exact exposed.imp (pres i _ bd.2.1 _ (by omega)).mp (pres i _ (by omega) _ bd.1).mp
    · exact .inr ⟨high i _ bd.1 h, high i _ bd.2.1 (fun h' => h (before.mpr h'))⟩

theorem Bank.distinct (h : Bank k D r) (i j : Fin n) (x y : Nat)
    (hx : x < count k) (hy : y < count k) (e : r i x = r j y) :
    i = j ∧ x = y := by
  have hi := h.ranges i x hx
  have hj := h.ranges j y hy
  have := h.room
  unfold Low High at hi hj
  have ij : i = j := Fin.ext (by omega)
  subst j
  exact ⟨rfl, (h.localOK i).1 x hx y hy e⟩

theorem Bank.bounds (h : Bank k D r) (i : Fin n) (x : Nat) (hx : x < count k) :
    (0 < r i x ∧ r i x ≤ 20*n) ∨ (D < r i x ∧ r i x ≤ D + 20*n) := by
  have hh := h.ranges i x hx
  unfold Low High at hh
  omega

end ThreeRows.Stamps
