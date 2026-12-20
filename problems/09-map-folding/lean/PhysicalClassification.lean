import MachineCompleteness
import RowWeight

/-! Independent statement check for problem 09. Quantify over physical grids
and their orders, without invoking the input parser in the specification. -/
namespace ThreeRows.Bounded.Tableau
open Bits Physical MapFolding

def physicalLanguage (w : Word) : Prop :=
  ∃ n : Nat, 0 < n ∧ ∃ m : Assignment n,
    labels w = serialize m ∧ ∃ o, ValidStack m o

private theorem read_position {n i : Nat} (hn : 0 < n) (hi : i < 5*n-3)
    (v : Array Nat) :
    inRow (readLabels n v) (i/(2*n-1)) (i%(2*n-1)) = (v[i]! == 0) := by
  let r := i/(2*n-1)
  let z := i%(2*n-1)
  have hz : z < 2*n-1 := Nat.mod_lt _ (by omega)
  have eq : r*(2*n-1)+z = i := by
    unfold r z
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hr : r < 3 := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_right (2*n-1) (show 3 ≤ r by omega)
    omega
  change inRow _ r z = _
  unfold inRow
  split
  · split
    · rw [eastBit, dif_pos (by omega)]
      simp only [readLabels, if_pos (show r < 2 by omega)]
      rw [show r*(2*n-1)+2*(z/2) = i by omega]
    · rw [southBit, dif_pos (by omega)]
      simp only [readLabels]
      rw [show r*(2*n-1)+2*(z/2)+(if z/2+1 < n then 1 else 0) = i by split <;> omega]
  · have sz : z < n-1 := by
      have h : r = 2 := by omega
      rw [h] at eq
      omega
    rw [eastBit, dif_pos ⟨hr,sz⟩]
    simp only [readLabels, if_neg (show ¬ r < 2 by omega), eq]

theorem serialize_read {n : Nat} (hn : 0 < n) (v : Array Nat)
    (len : v.size = 5*n-3) (bin : ∀ b ∈ v, b = 0 ∨ b = 1) :
    serialize (readLabels n v) = v := by
  apply Array.ext
  · rw [bit_count, len]
  intro i _ hi
  simp only [serialize, Array.getElem_ofFn]
  rw [read_position hn (show i < 5*n-3 by omega), getElem!_pos v i hi]
  rcases bin _ (Array.getElem_mem hi) with h|h <;> simp [h,Physical.digit]

theorem physical_eq : physicalLanguage = foldable := by
  funext w
  apply propext
  constructor
  · rintro ⟨n,hn,m,eq,s⟩
    unfold foldable
    rw [eq]
    unfold accepts
    rw [width_read hn m]
    exact ⟨hn,bit_count m,binary m,by rwa [round_trip]⟩
  · intro ok
    obtain ⟨hn,len,bin,s⟩ := ok
    exact ⟨_,hn,_,(serialize_read hn _ len bin).symm,s⟩

theorem physical_classification :
    NPComplete physicalLanguage ∧
    (Deterministic physicalLanguage ↔ ∀ L, Deterministic L ↔ Nondeterministic L) := by
  rw [physical_eq]
  exact ⟨np_complete,polynomial_iff⟩

/-- Every output, including a negative instance, is an actual physical map.
At each length a single family supplies the two cuts per bit, fixes both
seams and preserves the number of mountain creases along each row. -/
theorem physical_reduction {L : Word → Prop} (h : Nondeterministic L) :
    ∃ u : Word → Word, TapeMachine.Prints u ∧
      (∀ w, L w ↔ physicalLanguage (u w)) ∧
      ∀ k, ∃ (d : Nat) (g : Word → Assignment d) (a b : Fin k → Nat),
        0 < d ∧ Pairs k d g a b ∧
        (∀ w z : Word, w.size = k → z.size = k → ∀ r, mountains (g w) r = mountains (g z) r) ∧
        ∀ w : Word, w.size = k →
          labels (u w) = serialize (g w) ∧ (L w ↔ ∃ o, ValidStack (g w) o) := by
  obtain ⟨u,pr,ok,all⟩ := six_occurrences h
  refine ⟨u,pr,by rw [physical_eq]; exact ok,fun k => ?_⟩
  obtain ⟨d,g,a,b,hd,pairs,read⟩ := all k
  exact ⟨d,g,a,b,hd,pairs,fun _ _ hw hz => pairs.preserved hw hz,read⟩

#print axioms physical_classification
#print axioms physical_reduction
end ThreeRows.Bounded.Tableau
