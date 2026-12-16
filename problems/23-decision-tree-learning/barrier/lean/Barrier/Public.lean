import Barrier.Large

/-! An explicit version of the Boolean encoder. The equalities below
apply for any choice of the finite public tables meeting the listed
capacity conditions. They do not involve a satisfying assignment. -/

open Finset
namespace UniformBarrier

namespace System

variable {R J E : Type} [DecidableEq R] [Fintype J] [DecidableEq E] {b : ℕ}
    (G : System R J E b) (χ : Input (Block b) → Color b)
    (base : Color b → Input (Block b)) (h : ℕ)

/-- Evaluate directly by scanning the finite data. -/
def check (x : Input (Wire R E b)) : Bool :=
  decide (∃ j, (∀ r ∈ G.members j, χ (word x r) = G.color j r) ∧
    (G.exceptions base j x).card ≤ h ∧ ∀ e ∈ G.aux j, x (.inr e) = G.value j e)

omit [DecidableEq R] [DecidableEq E] in
theorem check_eq : G.check χ base h = G.oracle χ base h := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [oracle_spec]
  simp [check, Pass, and_assoc]

end System

namespace Public

private theorem loadset {J V : Type} [Fintype J] [Fintype V] [LinearOrder V]
    [DecidableEq J] {p l : ℕ} (B : ℕ) (L : V → Finset J) (cluster : V → Fin p)
    (pl : 0 < l) (limit : ∀ s, (L s).card ≤ l) (e : Layout.Aux J V B) :
    ∃ S : Finset J, S.card ≤ 2*l ∧ ∀ j, e ∈ Layout.wires B L cluster j → j ∈ S :=
  ⟨_, Layout.wire_load B L cluster pl limit e,
    fun _ he => mem_filter.mpr ⟨mem_univ _, he⟩⟩

variable {R J : Type} [Fintype J] [DecidableEq J] [DecidableEq R]
  {p b : ℕ} [Fintype R] [LinearOrder (Slot R b)]

/-- The ordered representative of a comparison, and the guard
requirements, are fixed by the lists and clusters alone. -/
def layout (a : J → Finset R) (c : J → R → Color b)
    (cluster : Slot R b → Fin p) (B : ℕ) :
    System R J (Layout.Aux J (Slot R b) B) b :=
  ⟨a, c, Layout.wires B (contents a c) cluster, Layout.want B (contents a c)⟩

variable (a : J → Finset R) (c : J → R → Color b)
  (cluster : Slot R b → Fin p) (χ : Input (Block b) → Color b)
  (base : Color b → Input (Block b))

/-- No existential choice of the raw Boolean function. This applies
to every public table, slot assignment and clustering meeting the
capacity and extension conditions. -/
theorem properties {B k K w W d m D h l : ℕ}
    (fill : ∀ S : Finset (Block b), S.card ≤ b →
      ∀ x : Input (Block b), ∀ u : Color b, ∃ y, Agrees S y x ∧ χ y = u)
    (normal : ∀ u, χ (base u) = u)
    (limit : ∀ s, (contents a c s).card ≤ l)
    (cap : ∀ i, (univ.filter fun s => cluster s = i).card ≤ B)
    (rare : 2 * Fintype.card J ≤ 2^B)
    (deg : ∀ r, (univ.filter fun j => r ∈ a j).card ≤ d)
    (pl : 0 < l) (rows : ∀ j, (a j).card ≤ w)
    (width : (8*b+B)*w+B ≤ W) (pos : 0 < b) (mark : D ≤ K*b)
    (mp : 0 < m) (cost : 8*D*l ≤ m) (allow : 4*D*d ≤ m*h) :
    let f := (layout a c cluster B).check χ base h
    (∀ U : Finset R, U.card ≤ k → (∀ j, ∃ r ∈ U, r ∈ a j) →
      Builds (fun x => f x = true) (2^(8*b*k+k) * (1+W*(1+w*2^(8*b))^h)^(p*l))) ∧
    (Gap a K m → Far f D W) := by
  let G := layout a c cluster B
  dsimp only
  rw [System.check_eq]
  have bound : ∀ j, (G.members j).card * (8*b) + (G.aux j).card ≤ W := by
    intro j
    have little := (owners_bound a c j).trans (rows j)
    have hU := Layout.wire_upper B (contents a c) cluster cap j
    change (a j).card * (8*b) + (Layout.wires B (contents a c) cluster j).card ≤ W
    linarith only [width, hU, Nat.mul_le_mul_right B little,
      Nat.mul_le_mul_right (8*b) (rows j)]
  constructor
  · intro U hU cover
    have yes := G.upper χ base (h := h) cluster
      (fun _ _ => Layout.contest B (contents a c) cluster) limit rows bound U hU cover
    simpa only [Fintype.card_fin] using yes
  intro gap
  have price : 4*D*(2*l) ≤ m := by linarith only [cost]
  have big : ∀ j, B ≤ (G.aux j).card := Layout.wire_lower B (contents a c) cluster
  have load : ∀ e, (univ.filter fun j => e ∈ G.aux j).card ≤ 2*l := by
    intro e
    obtain ⟨S, hs, sub⟩ := loadset B (contents a c) cluster pl limit e
    exact (card_le_card (fun j hj => sub j (mem_filter.mp hj).2)).trans hs
  change Far (G.oracle χ base h) D W
  intro t ht
  exact G.lower χ base (K := K) (m := m) (u := 2*l) (B := B) (d := d) (h := h) (W := W) (D := D)
    gap deg load bound big rare pos mark mp price allow fill normal t ht

end Public

namespace Game

set_option synthInstance.maxSize 4096

variable {V E Y X : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Y] [DecidableEq Y] [Inhabited Y] [Fintype X] [DecidableEq X]
    (I : Game V E Y) {k h p B b n : ℕ} (group : V → Fin k)
    [LinearOrder (Slot (Row group Y) b)]
    (c : I.Rect → Row group Y → Color b)
    (cluster : Slot (Row group Y) b → Fin p)
    (χ : Input (Block b) → Color b) (base : Color b → Input (Block b))
    (index : Padded (I.Raw group B b) X ≃ Fin n)

/-- An explicit membership answer from the finite public data. -/
def answer (h : ℕ) (x : Input (Fin n)) : Bool :=
  balanced X ((Public.layout (I.incidence group) c cluster B).check χ base h)
    (reindex index x)

/-- All valid supplied tables and all coordinate numberings work.
The same code computes the Boolean oracle on the entire cube. -/
theorem explicit_gap {K T d l W D r : ℕ}
    (size : ∀ g, (univ.filter fun v => group v = g).card ≤ h)
    (loads : ∀ g, (I.agenda group g).card ≤ d)
    (fill : ∀ S : Finset (Block b), S.card ≤ b →
      ∀ x : Input (Block b), ∀ u : Color b, ∃ y, Agrees S y x ∧ χ y = u)
    (normal : ∀ u, χ (base u) = u)
    (limit : ∀ s, (contents (I.incidence group) c s).card ≤ l)
    (cap : ∀ i, (univ.filter fun s => cluster s = i).card ≤ B)
    (mp : 0 < Fintype.card E) (ht : 0 < T) (pl : 0 < l) (pb : 0 < b)
    (budget : 8*K*d ≤ Fintype.card E * T)
    (rare : 2*(Fintype.card E * 4^Fintype.card Y) ≤ 2^B)
    (width : (8*b+B)*(2*Fintype.card Y^h)+B ≤ W)
    (mark : D ≤ K*b) (cost : 8*D*l ≤ Fintype.card E)
    (allow : 4*D*(d*4^Fintype.card Y) ≤ Fintype.card E*h)
    (fit : 2*(2^(8*b*k+k)*(1+W*(1+2*Fintype.card Y^h*2^(8*b))^h)^(p*l)) ≤ n)
    (clock : 4*n^r ≤ 2^D) (precision : 256*4*2^W < n) :
    I.TreeGap (I.Low T) r n (I.answer group c cluster χ base index h) := by
  have rarity := (Nat.mul_le_mul_left 2 I.terms_bound).trans rare
  obtain ⟨up, down⟩ := Public.properties (k := k) (I.incidence group) c cluster χ base
    fill normal limit cap rarity (I.degree_bound group loads) pl (I.width_bound group size)
    width pb mark mp cost allow
  let f := (Public.layout (I.incidence group) c cluster B).check χ base h
  refine ⟨?_, ?_, ?_⟩
  · have bal := exact_balance (X := X) f
    rw [← reindex_count index, ← Fintype.card_congr (reindex index)] at bal
    simpa only [answer, f, Input, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using bal
  · intro sat
    obtain ⟨U,hU,covers⟩ := I.cover group sat
    obtain ⟨t,htree,he⟩ := (up U (by simpa using hU) covers).padded X
    refine ⟨t.rename index, (t.rename_size index).le.trans (htree.trans fit), ?_⟩
    intro x
    rw [Tree.rename_run]
    exact Bool.eq_iff_iff.mpr (he (reindex index x))
  intro low
  have far : Far f D W := down (I.gap group ht low budget loads)
  exact (Far.reindexing (f := balanced X f) (padded_lower far) index).inverse_dimension
    clock precision

end Game
end UniformBarrier
