import Aligned
import WindowTable

/-!
A bounded marked factor occurs in one fixed finite tape. A single
source pair suffices after enough iterations of the source morphism.
All tape boundaries, including those internal to the larger blocks,
are retained.
-/

namespace FormulaAvoidability.B5.Marked

def pairs : Dictionary := [[0,1],[0,4],[1,0],[1,2],[2,1],[2,3],[3,0],[3,4],[4,2]]

private theorem coveredPairs : Covers 2 pairs := by
  exact covers_of_closed (n := 1) (ok := fun s => decide (s ∈ pairs))
    (fun _ h => of_decide_eq_true h) (by decide) (by decide) (by decide)

private def occursIn (u v : List Letter) : Bool :=
  (List.range v.length).any (fun i => (v.drop i).take u.length == u)

private theorem occurs_ok {u v : List Letter} (h : occursIn u v = true) : u <:+: v := by
  obtain ⟨i, _, g⟩ := List.any_eq_true.mp h
  have hp := (List.take_prefix u.length (v.drop i)).isInfix.trans
    (List.drop_suffix i v).isInfix
  rwa [eq_of_beq g] at hp

private theorem containedPairs {u : List Letter}
    (size : u.length ≤ 2) (occ : Factor presentation.limit u) :
    u <:+: iterate 5 := by
  cases u with
  | nil => exact List.nil_infix
  | cons x v =>
    by_cases empty : v = []
    · subst v
      exact occurs_ok ((show ∀ y, occursIn [y] (iterate 5) = true by decide) x)
    have big : 0 < v.length := List.length_pos_iff.mpr empty
    have mem := coveredPairs _ (by simp only [List.length_cons] at size ⊢; omega) occ
    have all : pairs.all (fun p => occursIn p (iterate 5)) = true := by decide
    exact occurs_ok (List.all_eq_true.mp all _ mem)

private theorem two_blocks {g : Letter → List α} {k : Nat}
    (large : ∀ x, k ≤ (g x).length) {s : List α} (size : s.length ≤ k)
    {u : List Letter} (occ : s <:+: u.flatMap g) :
    ∃ v, v <:+: u ∧ v.length ≤ 2 ∧ s <:+: v.flatMap g := by
  induction u with
  | nil => exact ⟨[],List.infix_rfl,by decide,occ⟩
  | cons x u ih =>
    obtain ⟨p,q,h⟩ := occ
    rw [List.append_assoc, List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨r,a,b⟩|⟨r,_,b⟩
    · cases u with
      | nil =>
        exact ⟨[x],List.infix_rfl,by simp,p,q,by simpa [List.append_assoc] using h⟩
      | cons y u =>
        have hs : s <+: r ++ (g y ++ u.flatMap g) := ⟨q, by simpa using b⟩
        have hs' : s <+: r ++ g y :=
          List.prefix_of_prefix_length_le hs
            ⟨u.flatMap g, List.append_assoc _ _ _⟩
            (by rw [List.length_append]; have := large y; omega)
        obtain ⟨t,ht⟩ := hs'
        refine ⟨[x,y],(List.prefix_append [x,y] u).isInfix,by simp,p,t,?_⟩
        simp only [List.append_assoc, ht, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, a]
    · obtain ⟨v,hv,n,inside⟩ := ih ⟨r,q,by rw [List.append_assoc]; exact b.symm⟩
      exact ⟨v, hv.trans (List.suffix_cons x u).isInfix,n,inside⟩

def segment (m : Letter → List β) : Nat → Letter → Tape β
  | 0 => block m
  | j+1 => fun x => (source x).flatMap (segment m j)

theorem segment_at (m : Letter → List β) (n j : Nat) :
    encode m (iterate (n+j)) = (iterate n).flatMap (segment m j) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [show n + (j+1) = n+1+j by omega, ih, ← iterate_step]
    simp only [segment, apply, List.flatMap_assoc]

theorem segment_zero (m : Letter → List β) (j : Nat) :
    segment m j 0 = encode m (iterate j) := by
  simpa [iterate] using (segment_at m 0 j).symm

private theorem marked_le {m : Letter → List β} {n j : Nat} (h : n ≤ j) :
    encode m (iterate n) <+: encode m (iterate j) := by
  induction j with
  | zero =>
    have e : n = 0 := by omega
    subst n
    exact List.prefix_rfl
  | succ j ih =>
    by_cases e : n = j+1
    · subst n
      exact List.prefix_rfl
    obtain ⟨q,hq⟩ := presentation.nested j
    change iterate j ++ q = iterate (j+1) at hq
    exact (ih (by omega)).trans ⟨encode m q, by rw [← encode_append, hq]⟩

/-- Only the two-factor dictionary and five block lengths are checked by
finite calculations. The bound applies to every marked occurrence. -/
theorem finite_tape {m : Letter → List β} {k j : Nat}
    (large : ∀ x, k ≤ (segment m j x).length)
    {s : Tape β} (hs : Present m s) (size : s.length ≤ k) :
    s <:+: segment m (5 + j) 0 := by
  obtain ⟨n,inside⟩ := hs
  have raised := inside.trans (marked_le (m := m) (Nat.le_add_right n j)).isInfix
  rw [segment_at] at raised
  obtain ⟨v,hv,nv,h⟩ := two_blocks large size raised
  have present : Factor presentation.limit v := presentation.factor_of_stage (n := n) hv
  obtain ⟨p,q,eq⟩ := containedPairs nv present
  rw [segment_zero, segment_at, ← eq, List.flatMap_append, List.flatMap_append]
  exact h.trans ⟨p.flatMap _,q.flatMap _,rfl⟩

def Cap (m : Letter → List β) (k : Nat) (t : Tape β) :=
  ∀ s, Present m s → s.length ≤ k → s <:+: t

theorem binary_cap : Cap codingOne 100 (segment codingOne 13 0) := by
  exact fun _ h n => finite_tape (j:=8) (by decide +kernel) h n

theorem source_cap : Cap source 44 (segment source 14 0) := by
  exact fun _ h n => finite_tape (j:=9) (by decide +kernel) h n

#print axioms binary_cap
#print axioms source_cap

end FormulaAvoidability.B5.Marked
