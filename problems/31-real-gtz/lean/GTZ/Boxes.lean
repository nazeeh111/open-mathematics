import GTZ.Routing
import GTZ.Ordering
import GTZ.Grid

/-!
The remaining statement is the precise finite-cover lemma. There are twenty
signed coordinates, of which nine are free, and 28 possible terminal masks.
-/
noncomputable section
namespace GTZ
open Motion Matrix

namespace Shape

def reference : Shape → IVec
  | .a => refA
  | .brow .. => refB
  | .bcol .. => refB
  | .c .. => refC

def front (i j : Fin 3) : Motion :=
  let r := if i = 0 then Motion.refl else if i = 1 then row12 else row13
  let c := if j = 0 then Motion.refl else if j = 1 then col12 else col13
  r.thenDo c

def back (i j : Fin 3) : Motion :=
  let r := if i = 0 then row13 else if i = 1 then row23 else Motion.refl
  let c := if j = 0 then col13 else if j = 1 then col23 else Motion.refl
  r.thenDo c

def align : Shape → Motion
  | .a => Motion.refl
  | .brow i j => front i j
  | .bcol i j => (front i j).thenDo turn
  | .c i j => back i j

theorem valid (s : Shape) : Model s.reference :=
  match s with
  | .a => Or.inl rfl
  | .brow .. => Or.inr (Or.inl rfl)
  | .bcol .. => Or.inr (Or.inl rfl)
  | .c .. => Or.inr (Or.inr rfl)

abbrev Aligned (s : Shape) := ∀ i : Index,
  s.active (s.align.e i) = true ↔ s.reference i ≠ 0

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem alignedA : Aligned .a := by decide +kernel
theorem alignedB : ∀ i j, Aligned (.brow i j) := by decide +kernel
theorem alignedBT : ∀ i j, Aligned (.bcol i j) := by decide +kernel
theorem alignedC : ∀ i j, Aligned (.c i j) := by decide +kernel

theorem aligned (s : Shape) : Aligned s :=
  match s with
  | .a => alignedA
  | .brow i j => alignedB i j
  | .bcol i j => alignedBT i j
  | .c i j => alignedC i j

def contains (s : Shape) (p : Vector20) : Prop :=
  ∀ i, if s.active i then (3 : ℝ)/5 < |p i| else |p i| ≤ 1/400

end Shape

/-- Proposition 4.1, the external input. No reference to frames, singular
values, the desired conclusion, or the local rigidity estimates occurs here. -/
def BoxCover : Prop :=
  ∀ p : Vector20, Coordinates p → (∀ i, |p i| ≤ 1) → Filters (squares p) →
    OrderedBox p → ∃ s : Shape, s.contains p

theorem geometric_of_box_cover (h : BoxCover) : GeometricCover :=
  fun p hc hb hf =>
    (ordered_orbit hc hb hf).elim fun m ho =>
      have hn : ∀ i, |m.act p i| ≤ 1 := fun i => (m.magnitude p i).le.trans (hb _)
      have ht : Filters (squares (m.act p)) :=
        perm_filters m.coeff (fun i =>
          (sq_abs _).symm.trans ((congrArg (fun x : ℝ => x^2) (m.magnitude p i)).trans
            (sq_abs _))) hf
      (h _ (m.valid p hc) hn ht ho).elim fun s hs =>
        let g := m.thenDo s.align
        have eq : ∀ i, |g.act p i| = |m.act p (s.align.e i)| :=
          s.align.magnitude (m.act p)
        ⟨g.act p, s.reference, g.e, g.valid _ hc, s.valid, g.fix, g.coeff, g.magnitude p,
          fun i hi => (show (3:ℝ)/5 < |m.act p (s.align.e i)| from
            by simpa only [if_pos ((s.aligned i).mpr hi)] using hs (s.align.e i)).trans_eq (eq i).symm,
          fun i hi => (eq i).le.trans (show |m.act p (s.align.e i)| ≤ 1/400 from
            by simpa only [if_neg (show s.active (s.align.e i) ≠ true from
              fun h' => (s.aligned i).mp h' hi)] using hs (s.align.e i))⟩

theorem real_six_three_of_box_cover (h : BoxCover)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ π : Split, ∀ x : V, energy x ≤ 6 * energy (topRows U π *ᵥ x) :=
  real_six_three_of_geometric_cover (geometric_of_box_cover h) U hU

end GTZ
