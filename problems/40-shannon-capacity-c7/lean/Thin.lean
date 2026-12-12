import Certificates
namespace Seven
set_option maxHeartbeats 1600000

/-- The masks for individual labels must be disjoint. The prefix masks
    are cumulative supersets, so they can be checked one step at a time. -/
def Column.cumulative (p : Column) (acc : Nat → Nat) (i : Nat) : Bool :=
  Nat.beq (acc i &&& p.occ i) 0 &&
  Nat.beq (acc (i+1)) (acc i ||| p.occ i)

theorem Column.different {p : Column} {acc : Nat → Nat}
    (cum : ∀ i<p.count, p.cumulative acc i = true)
    {i j x : Nat} (a : i<p.count) (b : j<p.count)
    (u : (p.occ i).testBit x = true) (v : (p.occ j).testBit x = true) :
    i = j := by
  simp only [cumulative,Bool.and_eq_true,Nat.beq_eq] at cum
  have chain : ∀ l r, l<r → r≤p.count → (p.occ l).testBit x = true →
      (acc r).testBit x = true := by
    intro l r lr bound present
    induction r with
    | zero => omega
    | succ r ih =>
      rw [(cum r (by omega)).2,Nat.testBit_or,Bool.or_eq_true]
      by_cases eq : l=r
      · exact Or.inr (eq ▸ present)
      · exact Or.inl (ih (by omega) (by omega))
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (disjoint (cum j b).1 (chain i j h (by omega) u) v)
  · exact h
  · exact False.elim (disjoint (cum i a).1 (chain j i h (by omega) v) u)

def Column.unionOcc (p : Column) (labels : List Nat) : Nat :=
  labels.foldr (fun j mask => p.occ j ||| mask) 0

theorem Column.witness {p : Column} {labels : List Nat} {x : Nat}
    (h : (p.unionOcc labels).testBit x = true) :
    ∃ j ∈ labels, (p.occ j).testBit x = true := by
  unfold unionOcc at h
  induction labels with
  | nil => simp at h
  | cons a t ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨j,hj,hbit⟩ := ih h
      exact ⟨j,by simp [hj],hbit⟩

/-- For each label, certify only those geometrical exclusions which
    will be used in this column. Every other row bit can be set to one. -/
def Column.thin (p : Column) (lib : Catalog) (n : Nat)
    (labels : Nat → List Nat) (u : Nat) : Bool :=
  decide (p.ref u < lib.count) &&
  (labels u).all (fun v => decide (v < p.count) && lib.apart (p.ref u) (p.ref v)) &&
  Nat.beq (p.touch u ||| p.unionOcc (labels u)) (2^n-1)

theorem thin_ok {lib : Catalog} {c d s} (hs : lib.sound c d s)
    {n : Nat} (p : Column) {labels : Nat → List Nat} {acc : Nat → Nat}
    (cum : ∀ i<p.count, p.cumulative acc i = true)
    (lab : ∀ u<p.count, p.thin lib n labels u = true)
    (row : ∀ i<n, p.rowOK i = true) :
    Realizes c n d (p.layer lib) (fun i => s (p.entry i)) := by
  simp only [Column.thin,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq,
    List.all_eq_true] at lab
  simp only [Column.rowOK,Bool.and_eq_true,decide_eq_true_eq] at row
  intro i hi
  have lu := lab _ (row i hi).1
  have good := hs _ lu.1.1
  refine ⟨good.1,good.2.1,?_⟩
  intro j hj miss
  change (p.touch (p.idAt i)).testBit j = false at miss
  have full := congrArg (fun m : Nat => m.testBit j) lu.2
  simp only [Nat.testBit_or,miss,Bool.false_or,Nat.testBit_two_pow_sub_one,
    decide_eq_true hj] at full
  obtain ⟨v,hv,bits⟩ := Column.witness full
  have pair := lu.1.2 _ hv
  have eq := Column.different cum pair.1 (row j hj).1 bits (row j hj).2
  rw [eq] at pair
  exact good.2.2 _ (lab _ (row j hj).1).1.1 pair.2
end Seven
