import LowerBlock

/-! All forest leaves are on the same side of an available cut.
Hence they lie in one block. Each other block is active on switching
the initial sign, with all its ranks and its order left intact. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y p : Nat} {v : List Nat}

/-- Descent by the sum of the two lengths finds a leaf. -/
theorem Good.find_tip (g : r.Good) (s : r.Branch i) :
    ∃ p, r.Tip p ∧ r.touch i p := by
  generalize t : r.spanSize i=n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases e : ∃ j, j<r.len ∧ r.transit i j
    · obtain ⟨j,u,w⟩ := e
      obtain ⟨p,d,h⟩ := ih (r.spanSize j) (by have := g.smaller_span u w; omega)
        ⟨u,g.child s.within u s.pulse w.2⟩ rfl
      refine ⟨p,d,.inr ?_⟩
      rcases h with rfl|h
      · exact w
      exact w.trans h
    exact ⟨i,⟨s.within,s.pulse,fun j u w => e ⟨j,u,w⟩⟩,.inl rfl⟩

theorem Branch.in_full (s : r.Branch i) : i∈r.pulseList 0 r.len := by
  simp [pulseList,List.mem_range',s.within,s.pulse]

theorem Tip.in_full (t : r.Tip i) : i∈r.pulseList 0 r.len :=
  Branch.in_full ⟨t.within,t.pulse⟩

/-- A retained zero coordinate suffices to fix the additive constant
in a test for an available start. -/
theorem FlatLower.fixed (h : r.FlatLower v x) (a : p∈v)
    (z : r.wind x p=0) (e : k∈v) :
    r.lowerAt x k = if p<x then -1 else 0 := by
  rw [h k e p a,lowerAt,z]
  split <;> omega

theorem FlatLower.leaf_side (h : r.FlatLower (r.pulseList 0 r.len) x)
    (b : x≤r.len) (s : r.Tip i) (t : r.Tip j) : i<x ↔ j<x := by
  have d := h.fixed s.in_full (s.zero x b) t.in_full
  rw [lowerAt,t.zero x b] at d
  split at d <;> split at d <;> omega

/-- The positions of a single zero coordinate decide which of the
two sections is active. All steps of the interval must be retained.
The condition outside this interval is only on the two boundary cuts. -/
theorem FlatLower.interval (f : r.FlatLower v i) (g : r.FlatLower v (j+1))
    (a : p∈v) (l : r.wind i p=0) (t : r.wind (j+1) p=0)
    (o : i≤j) (b : j<r.len) (s : r.straight i) (q : r.straight j)
    (m : ∀ k, i≤k → k≤j → r.straight k → k∈v) :
    r.LowerBlock i j (if p<i then -1 else 0) (if p<j+1 then -1 else 0) :=
  ⟨o,b,s,q,fun k x y u => f.fixed a l (m k x y u),
    fun k x y u => g.fixed a t (m k x y u)⟩

theorem FlatLower.classify (f : r.FlatLower v i) (g : r.FlatLower v (j+1))
    (a : p∈v) (l : r.wind i p=0) (t : r.wind (j+1) p=0)
    (o : i≤j) (b : j<r.len) (s : r.straight i) (q : r.straight j)
    (m : ∀ k, i≤k → k≤j → r.straight k → k∈v) (c : r.Active) :
    (i≤p ∧ p≤j → (r.sectionAt i (j+1)).Active) ∧
    (p<i ∨ j<p → (r.sectionAt i (j+1)).otherSign.Active) := by
  have w := f.interval g a l t o b s q m
  constructor
  · rintro ⟨u,v⟩
    rw [if_neg (by omega),if_pos (by omega)] at w
    exact LowerBlock.standard (a₀:=0) w c
  intro e
  rw [show (if p<j+1 then (-1:Int) else 0) = (if p<i then -1 else 0) by
    split <;> split <;> omega] at w
  exact w.switched c

theorem Core.cut_block (c : r.Core) (o : i≤j) (b : j<r.len)
    (s : r.straight i) (q : r.straight j)
    (f : r.FlatLower (r.pulseList 0 r.len) i)
    (g : r.FlatLower (r.pulseList 0 r.len) (j+1)) (l : r.Tip p) :
    (i≤p ∧ p≤j → (r.sectionAt i (j+1)).Active) ∧
    (p<i ∨ j<p → (r.sectionAt i (j+1)).otherSign.Active) :=
  f.classify g l.in_full (l.zero i (by omega)) (l.zero _ b) o b s q
    (fun _ _ y t => Branch.in_full ⟨Nat.lt_of_le_of_lt y b,t⟩) c.active

#print axioms FlatLower.leaf_side
#print axioms FlatLower.classify
#print axioms Core.cut_block
end Morgan.Bank.Road
