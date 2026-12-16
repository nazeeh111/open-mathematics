import SeamOrder
import SlotPairs

/-! Characterization of the set of possible transmitted permutations. -/
namespace ThreeRows.Seams
open Lift Frames Transmission Columns
open MapFolding (ValidStack)

variable {f : Program} {o : Face f → Face f → Prop} {w : Stack}
    {r p q : Rank}

def Agree (f : Program) (p q : Rank) :=
  ∀ i j, i < f.p → j < f.p → (p i < p j ↔ q i < q j)

theorem Agree.feasible (h : Agree f p q) (r : FeasibleReading f p) : FeasibleReading f q := by
  constructor
  · intro i j hi hj ne
    have diff := r.distinct i j hi hj ne
    have a := h i j hi hj
    have b := h j i hj hi
    omega
  · intro i hi
    have e := ends hi
    exact (h _ _ e.1 e.2.1).mp (r.directions i hi)
  · intro i j hi hj ne side
    have h' (i j : Nat) (hi : i < f.p) (hj : j < f.p) :
        decide (p i < p j) = decide (q i < q j) := by simp [h i j hi hj]
    have a := r.pages i j hi hj ne side
    simp only [Ports.EvenPair, Ports.mix, Ports.parity] at a ⊢
    rw [h' i j (by omega) (by omega),h' i (j+1) (by omega) hj,
      h' (i+1) j hi (by omega),h' (i+1) (j+1) hi hj] at a
    exact a
  · intro k i j hk hi hj a b
    exact (h _ _ hi hj).mp (r.tests k i j hk hi hj a b)

theorem Carries.unique (hp : Carries f o p) (hq : Carries f o q) : Agree f p q := by
  intro i j hi hj
  have ht : 2 ≤ f.K := by unfold Program.K; omega
  have same := (hp 2 (by decide) ht 0 0 ⟨i,hi⟩ ⟨j,hj⟩).symm.trans
    (hq 2 (by decide) ht 0 0 ⟨i,hi⟩ ⟨j,hj⟩)
  exact same

theorem Carries.change (hp : Carries f o p) (eq : Agree f p q) : Carries f o q := by
  intro s lo hs u c i j
  rw [hp s lo hs u c i j,eq i j i.isLt j.isLt,eq j i j.isLt i.isLt]

theorem placed_read (h : Placed f p w) : Agree f (read (reading f w)) p := by
  intro i j hi hj
  have hs : 2 ≤ finish f := by unfold finish; omega
  have a := (h.terminals hs hi hj (t := 0) (u := 0) (by decide) (by decide)).1
  have e : style f 2 = .up := by simp [style,finish]
  have d : spot f 2 = 2 := by simp [spot]
  rw [e] at a
  simp only [Transmission.read,Frames.reading,sensor,d,e]
  change w (F f 2 i 0) < w (F f 2 j 0) ↔ p i < p j
  simpa [earlier] using a

/-- Consequence of all local checks, applicable to a particular order. -/
def Covered (f : Program) := ∀ {w}, Valid f w → Atlas f (reading f w)

theorem from_order (coverage : Covered f) (ok : ValidStack (assignment f) o) :
    ∃ r, FeasibleReading f r ∧ Carries f o r := by
  obtain ⟨w,h,shown⟩ := represent f ok
  have a := coverage h
  exact ⟨_,project_order a (boundary h),carries shown a⟩

theorem image (coverage : Covered f) (r : Rank) :
    FeasibleReading f r ↔ ∃ o, ValidStack (assignment f) o ∧ Carries f o r := by
  constructor
  · intro ok
    obtain ⟨cap,hcap⟩ := exists_bound f r
    have pieces := assembled checked_pairs ok hcap
    have h := pieces.valid ok
    let o := fun u v => assemble f r cap (atFace f u) < assemble f r cap (atFace f v)
    have shown : Shows f o (assemble f r cap) := fun _ _ => Iff.rfl
    exact ⟨o,realize_order h,(carries shown (coverage h)).change (placed_read pieces)⟩
  · rintro ⟨o,ok,seen⟩
    obtain ⟨p,hp,hq⟩ := from_order coverage ok
    exact (hq.unique seen).feasible hp

end ThreeRows.Seams
