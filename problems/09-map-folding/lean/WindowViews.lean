import BasicWindows

/-!
Composition of finite order restrictions. A view records the ranks on
the named lists of a window. Membership in View imposes only the edge
directions and page constraints of the window on its ranking. No
monotonicity of the named lists is part of that definition.
-/

namespace ThreeRows.Transmission

abbrev Word := List Nat
def Up (w : Word) := w.Pairwise Nat.lt

theorem up_iff (w : Word) : Up w ↔ ∀ p ∈ chain w, p.1 < p.2 := by
  induction w with
  | nil => simp [Up, chain]
  | cons x w ih =>
    cases w with
    | nil => simp [Up, chain]
    | cons y ys =>
      change Up (x :: y :: ys) ↔ ∀ p ∈ (x,y) :: chain (y :: ys), p.1 < p.2
      simp only [List.forall_mem_cons, ← ih, Up, List.pairwise_cons]
      constructor
      · intro h
        exact ⟨h.1.1,h.2⟩
      · rintro ⟨xy,h,rest⟩
        exact ⟨⟨xy, fun z hz => Nat.lt_trans xy (h z hz)⟩,h,rest⟩

def ranks (r : Rank) (ab : Pair) : Pair := (r ab.1,r ab.2)

def View (q : Test) (input output : List Word) : Prop :=
  ∃ r : Rank,
    (∀ i j, i < q.size → j < q.size → i ≠ j → r i ≠ r j) ∧
    (∀ e ∈ q.edges, r e.a < r e.b) ∧
    (∀ e ∈ q.edges, ∀ f ∈ q.edges, e.page = f.page → Separated r e f) ∧
    q.given.toList.map (ranks r) = input.flatMap chain ∧
    q.broken.toList.map (List.map (ranks r)) = output.map chain

theorem View.force {q : Test} {input output : List Word} (v : View q input output)
    (no : Impossible q) (hi : ∀ w ∈ input, Up w) : ∃ w ∈ output, Up w := by
  apply Classical.byContradiction
  intro not_out
  obtain ⟨r, hd, hdir, hpage, eq1, eq2⟩ := v
  apply no r
  refine ⟨hd,hdir,hpage,?_,?_⟩
  · intro p hp
    have hp' : ranks r p ∈ input.flatMap chain := by
      rw [← eq1]
      exact List.mem_map_of_mem (by simpa using hp)
    obtain ⟨w,hw,hw'⟩ := List.mem_flatMap.mp hp'
    exact (up_iff w).mp (hi w hw) _ hw'
  · intro ps hps
    apply (fails_iff r ps).mpr
    intro hall
    have hm : ps.map (ranks r) ∈ output.map chain := by
      rw [← eq2]
      exact List.mem_map_of_mem (by simpa using hps)
    obtain ⟨w,hw,hw'⟩ := List.mem_map.mp hm
    apply not_out
    refine ⟨w,hw,(up_iff w).mpr ?_⟩
    rw [hw']
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hall q hq

def single (u : Rank) : Word := guardWord.map u

/-- A guard uses its G indices even for g, with rows reflected before
indexing. Since 7 is odd, j%2 is the local checkerboard parity. -/
def weave (u v : Rank) : Word :=
  guardWord.flatMap fun j => if j%2 == 0 then [u j,v j] else [v j,u j]

def Linked (u v : Rank) : Prop := Up (weave u v) ∨ Up (weave v u)

theorem Linked.symm {x y : Rank} (l : Linked x y) : Linked y x := Or.symm l

theorem weave_first {u v} (w : Up (weave u v)) : u 0 < v 0 :=
  List.rel_of_pairwise_cons w (by exact .head _)

theorem weave_last {u v} (w : Up (weave u v)) : u 20 < v 20 := by
  have h : Up [u 20,v 20] := List.Pairwise.drop (i := 40) w
  exact List.rel_of_pairwise_cons h (by simp)

theorem only_guard {x} (h : View uniqueTest [] [single x]) : Up (single x) := by
  simpa using h.force no_unique (by simp)

def Triple (x y z : Rank) :=
  View (jointTest 0 0) [weave x y,weave z y] [weave x z,weave z x] ∧
  View (jointTest 0 1) [weave x y,weave y z] [weave x z,weave z x] ∧
  View (jointTest 1 1) [weave y x,weave y z] [weave x z,weave z x]

theorem common {x y z} (v : Triple x y z) (v' : Triple z y x)
    (xy : Linked x y) (zy : Linked z y) : Linked x z := by
  rcases xy with h|h <;> rcases zy with k|k
  · simpa [Linked] using v.1.force no_joint00 (by simp [h,k])
  · simpa [Linked] using v.2.1.force no_joint01 (by simp [h,k])
  · apply Linked.symm
    simpa [Linked] using v'.2.1.force no_joint01 (by simp [h,k])
  · simpa [Linked] using v.2.2.force no_joint11 (by simp [h,k])

/-- Real registers at one guard slot form a single equivalence class
as soon as all adjacent pairs are linked. -/
theorem connected {p : Nat} {u : Nat → Rank}
    (pairs : ∀ i, i+1 < p → Linked (u i) (u (i+1)))
    (triples : ∀ i j k, i < p → j < p → k < p → i ≠ j → j ≠ k → i ≠ k →
      Triple (u i) (u j) (u k)) :
    ∀ i j, i < p → j < p → i ≠ j → Linked (u i) (u j) := by
  have forward (i j : Nat) (lt : i < j) (hj : j < p) : Linked (u i) (u j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i = j
      · subst i; exact pairs j hj
      exact common (triples i j (j+1) (by omega) (by omega) hj e (by omega) (by omega))
        (triples (j+1) j i hj (by omega) (by omega) (by omega) (Ne.symm e) (by omega))
        (ih (by omega) (by omega)) (pairs j hj).symm
  intro i j hi hj ne
  by_cases h : i < j
  · exact forward i j h hj
  · exact (forward j i (by omega) hi).symm

end ThreeRows.Transmission
