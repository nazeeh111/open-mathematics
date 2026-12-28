import Direct.FairBridge
import Direct.FairLayout

/-! The same signed Boolean rule on every row-pair graph.
The parameter N need not be a square. For the grid application
the N bits name all edges between two fixed rows. -/
open UniformBarrier Direct.UniformCost Direct.UniformCost.Width
open Direct.Omission Direct.Read Finset
noncomputable section
namespace Direct.RowPair

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8000

def count (j k : ℕ) := 2^width j k

theorem positive (j k : ℕ) : 0 < count j k := Nat.two_pow_pos _

def target (j k r N : ℕ) (y : Input (Fin N)) :=
  label j k r (fill (rows N (count j k)) y)

theorem probe (j k r N : ℕ) (large : 2 * count j k ^ 3 ≤ N)
    (x : Input (Domain j k r)) :
    ∃ T : UniformBarrier.Tree (Fin N),
      4 * count j k * height T + N ≤ 2 * count j k * N ∧
      ∀ y, T.run y = target j k r N y x := by
  let z : Input (Coord j k r) := fun i => x (some i)
  have h := paid (N := N) (M := count j k) (addr_range z) large
  have p := query_all (rows N (count j k)) (addr z) (Width.empty j k r z)
  obtain ⟨T,⟨low,_⟩,same⟩ := (p.map (fun b => xor (x none) b)).tree
  exact ⟨T,le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ low) _) h,same⟩

theorem cheap (j k r N : ℕ) (y : Input (Fin N)) (nonzero : ∃ i, y i = true) :
    ∃ T : UniformBarrier.Tree (Domain j k r),
      (height T ≤ heightCap j k r ∧ T.leaves ≤ 2^heightCap j k r) ∧
      ∀ x, T.run x = target j k r N y x := by
  obtain ⟨i,h⟩ := nonzero
  have on : ¬Omission.empty (fill (rows N (count j k)) y) := by
    intro e
    exact Bool.false_ne_true (((empty_iff (positive j k) y).mp e i).symm.trans h)
  exact yes_tree _ _ _ _ on

theorem signed_value (j k r N : ℕ) (y : Input (Fin N)) (x : Input (Coord j k r)) :
    target j k r N y (Option.elim · false x) ≠ target j k r N y (Option.elim · true x) :=
  balanced _ _ _ _ x

theorem expensive (j k r N : ℕ) (hk : 0 < k) (hr : 0 < r)
    (T : DTree (Domain j k r)) :
    2^(r*k*9^(j+1) * (Fintype.card (Input (Domain j k r)) -
      2 * miss (target j k r N (fun _ => false)) T)) ≤
    T.leaves ^ (Fintype.card (Input (Domain j k r)) * 2^(j+1)) :=
  empty_bound _ _ _ hk hr _ ((empty_iff (positive j k) _).mpr (fun _ => rfl)) T

theorem on_third (j k r N a : ℕ) (hk : 0 < k) (hr : 0 < r)
    (T : DTree (Domain j k r)) (small : T.leaves ≤ 2^a)
    (few : 3 * miss (target j k r N (fun _ => false)) T ≤
      Fintype.card (Input (Domain j k r))) :
    r*k*9^(j+1) ≤ 3*a*2^(j+1) := by
  let U := Fintype.card (Input (Domain j k r))
  let E := miss (target j k r N (fun _ => false)) T
  have h : 2^(r*k*9^(j+1) * (U - 2*E)) ≤ (2^a)^ (U * 2^(j+1)) :=
    (expensive j k r N hk hr T).trans (Nat.pow_le_pow_left small _)
  rw [← pow_mul] at h
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  have le : 3*E ≤ U := few
  have s : U ≤ 3 * (U-2*E) := by omega
  have u : 0 < U := Fintype.card_pos
  apply le_of_mul_le_mul_right _ u
  have m := Nat.mul_le_mul_left (r*k*9^(j+1)) s
  linarith only [b,m]

theorem linear (j k r N : ℕ) (deep : 5^(j+1) ≤ width j k)
    (room : 2^(5*r*width j k) ≤ N)
    (y : Input (Fin N)) (nonzero : ∃ i, y i = true) :
    ∃ T : DTree (Domain j k r), T.leaves ≤ 2*N ∧
      ∀ x, T.run x = target j k r N y x := by
  obtain ⟨T,⟨_,low⟩,result⟩ := cheap j k r N y nonzero
  have h : heightCap j k r ≤ 5*r*width j k + 1 := by
    unfold heightCap
    linarith only [Nat.mul_le_mul_left r deep]
  refine ⟨T,low.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ?_),result⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ room

end Direct.RowPair
