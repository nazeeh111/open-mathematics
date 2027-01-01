import CellTableReader

/-!
Store arbitrary finite prefixes, twice for two-dimensional arrays.
Every lookup is unchanged, including requests outside the stored
range. Evaluate the intermediate inverse once per residue pair.
-/
namespace PalletLoading.Cells.Section

structure Cache where
  rows : Array (Array ℤ)
  fallback : Board

def materialize (m n : ℕ) (T : Board) : Cache :=
  ⟨Array.ofFn (fun i : Fin m => Array.ofFn (fun j : Fin n => T i.val j.val)),T⟩

def Cache.read (data : Cache) (i j : ℕ) : ℤ :=
  if hi : i < data.rows.size then
    let row := data.rows[i]
    if hj : j < row.size then row[j] else data.fallback i j
  else data.fallback i j

theorem read_eq (m n : ℕ) (T : Board) : (materialize m n T).read = T := by
  funext i j
  unfold Cache.read materialize
  simp [Array.getElem_ofFn]

@[noinline] def recoverTable (m n : ℕ) (R : Board) : Cache :=
  let data := materialize m n R
  let first := materialize m n (fun x j => recoverCycle m n (fun i => data.read i j) x)
  materialize m n (fun x y => recoverCycle n m (first.read x) y / ((m*n : ℕ) : ℤ))

theorem recover_eq (m n : ℕ) (R : Board) : (recoverTable m n R).read = readTable m n R := by
  simp only [recoverTable,read_eq]
  rfl

/-- Terms outside the selected residues vanish. Skip the unused
rows and columns before consulting the signed cell array. -/
def sampleSum (W H m n x y : ℕ) (T : Board) :=
  ∑ i ∈ Finset.range W, if i%m = x%m then
    ∑ j ∈ Finset.range H, if j%n = y%n then T i j else 0
  else 0

theorem sampleSum_eq (W H m n x y : ℕ) (T : Board) :
    sampleSum W H m n x y T = score W H (indicator m x) (indicator n y) T := by
  unfold sampleSum score
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i%m = x%m
  · rw [if_pos hi]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j%n = y%n <;> simp [indicator,hi,hj]
  · simp [indicator,hi]

@[noinline] def reconstructedCache (a b W H : ℕ) (V : Board) (G : Frame) (t : Bool) : Cache :=
  let m := other a b t
  let n := width a b t
  let signed := materialize W H (fun i j => 1 - fixedArray a b W H G i j - V i j)
  recoverTable m n (fun i j => sampleSum W H m n (i+(n-1)) (j+(m-1)) signed.read)

def reconstructed (a b W H : ℕ) (V : Board) (G : Frame) (t : Bool) : Board :=
  (reconstructedCache a b W H V G t).read

/-- Given any fitted interleaving and a common vacancy mask, the
reader recovers both slot tables of every feasible interleaving.
The reader needs no interior tiles. -/
theorem Completion.reconstructed_slots {a b W H : ℕ} {V : Board} {F G : Frame}
    (h : Completion a b W H V F) (pa : 0 < a) (pb : 0 < b)
    (cop : a.Coprime b) (sw : W < a*b) (sh : H < a*b)
    (chosen : SidesFit a b W H G) (same : SameBoundary F G) (t : Bool) :
    Agree (other a b t) (width a b t)
      (reconstructed a b W H V G t) (slotTable a b t F) := by
  simp only [reconstructed,reconstructedCache,read_eq,recover_eq,sampleSum_eq]
  exact h.read_slots pa pb cop sw sh chosen same t

end PalletLoading.Cells.Section
