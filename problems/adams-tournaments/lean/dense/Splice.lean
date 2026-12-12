import PathBridge

/-!
The two-ended reinsertion uses the original cycle convention, with a list
split into a displaced path P and the parts L,R on the other side.
All three lists are taken after extracting the two bridge letters.
-/
open OMA.S_opg_adams_conjecture OMA.AdamBridge

namespace Adam.Dense

variable {n : ℕ} {T : Fin n → Fin n → Prop}
variable {x w a b s h u v : Fin n} {P L R : List (Fin n)}

/-- Directed path segment with specified ends, possibly a singleton. -/
structure Segment (T : Fin n → Fin n → Prop) (i j : Fin n)
    (W : List (Fin n)) : Prop where
  chain : W.IsChain T
  first : W.head? = some i
  last : W.getLast? = some j

theorem Segment.singleton (i : Fin n) : Segment T i i [i] :=
  ⟨List.IsChain.singleton i, rfl, rfl⟩

theorem Segment.join (left : Segment T w s L) (right : Segment T h x R)
    (edge : T s h) : Segment T w x (L ++ R) := by
  have neL : L ≠ [] := fun z => by have f := left.first; rw [z] at f; cases f
  have neR : R ≠ [] := fun z => by have f := right.first; rw [z] at f; cases f
  refine ⟨left.chain.append right.chain ?_, ?_, ?_⟩
  · rw [left.last, right.first]
    simpa using edge
  · rw [List.head?_append_of_ne_nil _ neL, left.first]
  · rw [List.getLast?_append_of_ne_nil _ neR, right.last]

/-- Transplant the middle segment between two fresh letters.
The left and right segments can have one vertex. No rotation is counted
twice since membership is stated using the set of arcs itself. -/
theorem segment_reinsertion
    (f : T x w) (f' : ¬ T w x)
    (hp : Segment T u v P) (hl : Segment T w s L) (hr : Segment T h x R)
    (nd : (a :: b :: (P ++ L ++ R)).Nodup)
    (sa : T s a) (au : T a u) (vb : T v b) (bh : T b h) :
    let out := L ++ [a] ++ P ++ [b] ++ R
    (out.zip (out.rotate 1)).toFinset ∈ cycles T ∩ {C | (x,w) ∈ C} := by
  have outseg := (((hl.join (.singleton a) sa).join hp au).join
    (.singleton b) vb).join hr bh
  have perm : (L ++ [a] ++ P ++ [b] ++ R).Perm (a :: b :: (P ++ L ++ R)) := by
    have pa : (L ++ [a] ++ P ++ [b] ++ R).Perm
        (a :: (L ++ P ++ [b] ++ R)) := by
      simp only [List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have pb : (L ++ P ++ [b] ++ R).Perm (b :: (L ++ P ++ R)) := by
      rw [List.append_assoc (L ++ P) [b] R, List.singleton_append]
      exact List.perm_middle
    have pc : (L ++ P ++ R).Perm (P ++ L ++ R) :=
      List.perm_append_comm.append_right R
    exact pa.trans ((pb.trans (pc.cons b)).cons a)
  rw [cycles_inter_eq_image T x w f f']
  exact ⟨_, ⟨perm.symm.nodup nd, outseg.chain, outseg.first, outseg.last⟩, rfl⟩

/-- Closing a good input via two new connections gives a cycle
containing the tested arc, even when u = v. -/
theorem good_reinsertion
    (f : T x w) (f' : ¬ T w x) (hp : Segment T u v P)
    (nd : (w :: a :: (P ++ [b, x])).Nodup)
    (wa : T w a) (au : T a u) (vb : T v b) (bx : T b x) :
    let out := w :: a :: (P ++ [b, x])
    (out.zip (out.rotate 1)).toFinset ∈ cycles T ∩ {C | (x,w) ∈ C} := by
  have h := (((Segment.singleton w).join (.singleton a) wa).join hp au).join
    ((Segment.singleton b).join (.singleton x) bx) vb
  rw [cycles_inter_eq_image T x w f f']
  exact ⟨_, ⟨nd, h.chain, h.first, h.last⟩, rfl⟩

end Adam.Dense
