import Std

/-! Finiteness and acyclicity without an ambient graph library. -/
namespace Morgan.LineOrder

abbrev Pred := Nat → Prop
abbrev Edge := Nat → Nat → Prop

structure Loop (P : Pred) (r : Edge) where
  sel : Pred
  live : ∃ i, sel i
  sub : ∀ {i}, sel i → P i
  next : Nat → Nat
  prev : Nat → Nat
  after : ∀ {i}, sel i → sel (next i)
  before : ∀ {i}, sel i → sel (prev i)
  left : ∀ {i}, sel i → prev (next i) = i
  right : ∀ {i}, sel i → next (prev i) = i
  link : ∀ {i}, sel i → r i (next i)

def reps (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => reps f k (f x)

theorem move (f : Nat → Nat) (k x : Nat) :
    reps f (k+1) x = f (reps f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

theorem repeats (xs : List Nat) (g : Nat → Nat) (h : ∀ i, g i ∈ xs) :
    ∃ i k, g (i+k+1) = g i := by
  induction xs generalizing g with
  | nil => exact False.elim (List.not_mem_nil (h 0))
  | cons a xs ih =>
    by_cases many : ∃ i k, g (i+k+1) = g i
    · exact many
    by_cases has : ∃ i, g i = a
    · obtain ⟨i,rfl⟩ := has
      have t (j) : g (i+j+1) ∈ xs := by
        rcases List.mem_cons.mp (h (i+j+1)) with eq | mem
        · exact False.elim (many ⟨i,j,eq⟩)
        · exact mem
      obtain ⟨j,k,e⟩ := ih (fun j => g (i+j+1)) t
      refine ⟨i+j+1,k,?_⟩
      rw [show i+j+1+k+1 = i+(j+k+1)+1 by omega]
      exact e
    · apply ih g
      intro i
      exact (List.mem_cons.mp (h i)).resolve_left (fun e => has ⟨i,e⟩)

theorem existsLoop {P : Pred} {r : Edge} (xs : List Nat)
    (cov : ∀ i, P i → i ∈ xs) (live : ∃ i, P i)
    (adj : ∀ i, P i → ∃ j, P j ∧ r i j) : Nonempty (Loop P r) := by
  classical
  have ext (i) : ∃ j, P i → P j ∧ r i j := by
    by_cases t : P i
    · obtain ⟨j,hj⟩ := adj i t
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun e => False.elim (t e)⟩
  let f i := Classical.choose (ext i)
  have step {i} (hi : P i) : P (f i) ∧ r i (f i) := Classical.choose_spec (ext i) hi
  have stable (k i) (hi : P i) : P (reps f k i) := by
    induction k generalizing i with
    | zero => exact hi
    | succ k ih => exact ih _ (step hi).1
  obtain ⟨x,hx⟩ := live
  obtain ⟨i,k,eq⟩ := repeats xs (fun k => reps f k x) (fun k => cov _ (stable k x hx))
  have it (j) : reps f j (reps f i x) = reps f (i+j) x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [move,ih,Nat.add_succ,move]
  let S y := P y ∧ reps f (k+1) y = y
  have sf {y} (hy : S y) : S (f y) := by
    refine ⟨(step hy.1).1,?_⟩
    change reps f (k+1+1) y = f y
    rw [move,hy.2]
  have sf' (j y) (hy : S y) : S (reps f j y) := by
    induction j generalizing y with
    | zero => exact hy
    | succ j ih => exact ih _ (sf hy)
  refine ⟨⟨S,⟨reps f i x,stable i x hx,?_⟩,fun h => h.1,f,reps f k,sf,
    fun h => sf' k _ h,fun h => h.2,?_,fun h => (step h.1).2⟩⟩
  · rw [it,Nat.add_succ]
    exact eq
  · intro y hy
    rw [← move f k y]
    exact hy.2

structure Strict (P : Pred) (r : Edge) (h : Nat → Nat) : Prop where
  inj : ∀ {i j}, P i → P j → h i = h j → i = j
  inc : ∀ {i j}, P i → P j → r i j → h i < h j

theorem sort {P : Pred} {r : Edge} (xs : List Nat) (cov : ∀ i, P i → i ∈ xs)
    (acyclic : Loop P r → False) : ∃ h, Strict P r h := by
  classical
  by_cases live : ∃ i, P i
  · have sink : ∃ i, P i ∧ ∀ j, P j → ¬ r i j := by
      apply Classical.byContradiction
      intro hn
      apply False.elim
      have ext (i) (hi : P i) : ∃ j, P j ∧ r i j := by
        apply Classical.byContradiction
        intro he
        exact hn ⟨i,hi,fun j hj ij => he ⟨j,hj,ij⟩⟩
      exact (existsLoop (r := r) xs cov live ext).elim acyclic
    obtain ⟨a,ha,hend⟩ := sink
    let Q i := P i ∧ i ≠ a
    have less : Loop Q r → False := fun L =>
      acyclic ⟨L.sel,L.live,fun h => (L.sub h).1,L.next,L.prev,L.after,L.before,
        L.left,L.right,L.link⟩
    obtain ⟨v,hv⟩ := sort (P := Q) (r := r) (xs.erase a)
      (fun i hi => (List.mem_erase_of_ne hi.2).mpr (cov i hi.1)) less
    have bound : ∃ k, ∀ i ∈ xs, v i < k := by
      clear cov
      suffices ∀ l : List Nat, ∃ k, ∀ i ∈ l, v i < k from this xs
      intro l
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons x l ih =>
        obtain ⟨k,hk⟩ := ih
        refine ⟨k + v x + 1,?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | mem
        · omega
        · have := hk i mem
          omega
    obtain ⟨k,hk⟩ := bound
    refine ⟨fun i => if i = a then k else v i,?_,?_⟩
    · intro i j hi hj e
      have vi := hk i (cov i hi)
      have vj := hk j (cov j hj)
      by_cases ia : i = a
      · split at e <;> (try split at e) <;> omega
      by_cases ja : j = a
      · split at e <;> (try split at e) <;> omega
      rw [if_neg ia,if_neg ja] at e
      exact hv.inj ⟨hi,ia⟩ ⟨hj,ja⟩ e
    · intro i j hi hj ij
      have ia : i ≠ a := fun e => hend j hj (e ▸ ij)
      rw [if_neg ia]
      split
      · exact hk i (cov i hi)
      · exact hv.inc ⟨hi,ia⟩ ⟨hj,by assumption⟩ ij
  · exact ⟨id,fun _ _ h => h,fun {i} {_} hi => False.elim (live ⟨i,hi⟩)⟩
termination_by xs.length
decreasing_by
  have mem := cov a ha
  rw [List.length_erase_of_mem mem]
  have := List.length_pos_of_mem mem
  omega
end Morgan.LineOrder
