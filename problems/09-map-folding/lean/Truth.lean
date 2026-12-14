import EncodeBackward
import SeamImage

/-!
For each variable, the two selected passes are its positive signal and
its threshold. Every choice of an interior guard and a cell within it
gives one copy of the assignment, with the direction corrected by parity.
-/
namespace ThreeRows.Truth
open Stamps Encoding Transmission Seams Columns
open MapFolding (ValidStack)

variable {t l : Nat} {f : Formula t l} {r : Rank} {v : Fin t → Bool}

def bits (p : Rank) (i : Fin t) : Bool := decide (p (V i 1) < p (V i 7))

theorem sound (h : FeasibleReading (program f) r) : Models f (bits r) := by
  obtain ⟨R,z,a,b,m⟩ := extract t l r
  have eq : (bits r : Fin t → Bool) = (fun i => decide (a i 1 < a i 7)) := by
    funext i
    unfold bits
    rw [m.variableRank i 1 (by decide),m.variableRank i 7 (by decide)]
  rw [eq]
  exact decode_assignment f (variable_local h m) (clause_local h m) (comparisons h m)

theorem lift (h : Models f v) :
    ∃ p, FeasibleReading (program f) p ∧ bits p = v := by
  obtain ⟨R,z,a,b,sol,sign⟩ := complete_at f v h
  refine ⟨_,from_solution sol,?_⟩
  have m := flattened R z a b
  funext i
  apply Bool.eq_iff_iff.mpr
  unfold bits
  rw [m.variableRank i 1 (by decide),m.variableRank i 7 (by decide)]
  simpa only [decide_eq_true_eq] using sign i

def stamp (f : Formula t l) (i : Fin t) (k : Nat) (hk : k < 10) : Fin (program f).p :=
  ⟨V i k,var_total l i hk⟩

def Displays (f : Formula t l) (o : Face (program f) → Face (program f) → Prop)
    (s : Nat) (hs : s ≤ (program f).K) (u : Fin 3) (c : Fin 7) (v : Fin t → Bool) :=
  ∀ i : Fin t,
    let a := guardCell (program f) s hs u c (stamp f i 1 (by decide))
    let b := guardCell (program f) s hs u c (stamp f i 7 (by decide))
    (if (s+u.val+c.val)%2 = 0 then o a b else o b a) ↔ v i = true

variable {o : Face (program f) → Face (program f) → Prop}
         {s : Nat} {hs : s ≤ (program f).K} {u : Fin 3} {c : Fin 7}

theorem displays (h : Carries (program f) o r) (lo : 1 ≤ s) (hs : s ≤ (program f).K)
    (u : Fin 3) (c : Fin 7) :
    Displays f o s hs u c (bits r) := by
  intro i
  dsimp only
  rw [h s lo hs u c _ _,h s lo hs u c _ _]
  split <;> simp [stamp, bits, *]

theorem Displays.unique {w : Fin t → Bool}
    (a : Displays f o s hs u c v) (b : Displays f o s hs u c w) :
    v = w := by
  funext i
  exact Bool.eq_iff_iff.mpr ((a i).symm.trans (b i))

end ThreeRows.Truth
