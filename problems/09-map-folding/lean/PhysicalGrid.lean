import MapFolding
import OrderProof

/-! A bridge to this repository's original static flat-folding definition.
Row-major labels are read east then south, omitting absent boundary edges.
The test below uses the segment list of MapFolding itself.
-/

namespace ThreeRows.Physical
open MapFolding

def readLabels (n : Nat) (bits : Array Nat) : Assignment n where
  horizontalMountain := fun (r,j) =>
    bits[r.val * (2*n - 1) + 2*j.val + (if j.val+1 < n then 1 else 0)]! == 0
  verticalMountain := fun (r,j) =>
    bits[r.val * (2*n - 1) + (if r.val < 2 then 2*j.val else j.val)]! == 0

def index {n} (x : Cell n) := x.1.val * n + x.2.val

def vertex {n : Nat} (hn : 0 < n) (a : Nat) : Cell n :=
  (⟨(a / n) % 3, Nat.mod_lt _ (by decide)⟩, ⟨a % n, Nat.mod_lt _ hn⟩)

theorem index_vertex {n} (hn : 0 < n) {a} (ha : a < 3*n) :
    index (vertex hn a) = a := by
  have h : a / n < 3 := (Nat.div_lt_iff_lt_mul hn).mpr ha
  change (a / n % 3) * n + a % n = a
  rw [Nat.mod_eq_of_lt h, Nat.mul_comm]
  exact Nat.div_add_mod a n

@[simp] theorem vertex_index {n} (hn : 0 < n) (x : Cell n) :
    vertex hn (index x) = x := by
  rcases x with ⟨r,j⟩
  apply Prod.ext
  · apply Fin.ext
    change ((r.val*n+j.val) / n) % 3 = r.val
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn,
        Nat.div_eq_of_lt j.isLt, Nat.zero_add, Nat.mod_eq_of_lt r.isLt]
  · apply Fin.ext
    change (r.val*n+j.val) % n = j.val
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

def side : Side → Nat
  | .right => 0
  | .left => 1
  | .bottom => 2
  | .top => 3

theorem side_inj {a b : Side} (h : side a = side b) : a = b := by
  cases a <;> cases b <;> simp_all [side]

def arrow {n} (e : Crease n) : Arrow := ⟨index e.lower, index e.upper, side e.side⟩

def problem {n : Nat} (m : Assignment n) : Test :=
  ⟨3*n, ((segments n).map (fun i => arrow (m.segment i))).toArray, #[], #[]⟩

theorem from_stack {n : Nat} (hn : 0 < n) (m : Assignment n)
    (existsOrder : ∃ below, ValidStack m below) :
    ∃ r, Realizes (problem m) r := by
  obtain ⟨rank, ok⟩ := (exists_rank_iff_validStack m).mpr existsOrder
  obtain ⟨_, _, total, hinge, nocross⟩ := (check_iff m rank).mp ok
  let r := fun i : Nat => (rank (vertex hn i)).val
  have er (c : Cell n) : r (index c) = (rank c).val := by simp [r]
  have source (e : Arrow) (h : e ∈ (problem m).edges) :
      ∃ i, arrow (m.segment i) = e := by
    simp only [problem, Array.mem_toArray, List.mem_map] at h
    obtain ⟨i, _, he⟩ := h
    exact ⟨i, he⟩
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj ne
    have diff : vertex hn i ≠ vertex hn j := by
      intro h
      apply ne
      calc i = index (vertex hn i) := (index_vertex hn hi).symm
           _ = index (vertex hn j) := congrArg index h
           _ = j := index_vertex hn hj
    rcases total _ _ diff with h | h
    · exact Nat.ne_of_lt h
    · exact Nat.ne_of_gt h
  · intro e he
    obtain ⟨i, rfl⟩ := source e he
    simp only [arrow, er]
    exact hinge i
  · intro e he f hf hp
    obtain ⟨i, rfl⟩ := source e he
    obtain ⟨j, rfl⟩ := source f hf
    have h := nocross i j (side_inj hp)
    simp only [Separated, arrow, er]
    exact fun t => h (Or.inl t)
  · simp [problem]
  · simp [problem]

theorem no_stack {n : Nat} (hn : 0 < n) (m : Assignment n) (proof : Impossible (problem m)) :
    ¬ ∃ below, ValidStack m below := by
  intro h
  obtain ⟨r, hr⟩ := from_stack hn m h
  exact proof r hr

end ThreeRows.Physical
