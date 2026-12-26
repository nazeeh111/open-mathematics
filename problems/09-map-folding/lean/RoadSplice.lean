import VisibleReduction

/-! Decomposition at a maximal column, with the right subpath
read in its original order. -/
namespace Morgan.Bank.Road
open Sweep Comb Arches DiskWords

variable {r : Road} {k : Nat}

def rest (r : Road) (k : Nat) : Road where
  len := r.len-k
  wall i := r.wall (k+i)
  dir i := r.dir (k+i)

theorem Good.rest (g : r.Good) (l : k ≤ r.len) : (r.rest k).Good := by
  constructor
  · intro i j a b u v e
    change i ≤ r.len-k at u
    change j ≤ r.len-k at v
    obtain ⟨d,f⟩ := g.unique (i:=k+i) (j:=k+j) (a:=a) (b:=b) (by omega) (by omega) e
    exact ⟨by omega,f⟩
  · intro i j u v e
    change i ≤ r.len-k at u
    change j ≤ r.len-k at v
    exact g.seam (i:=k+i) (j:=k+j) (by omega) (by omega) (by omega)
  · intro i j a b u v p e
    change i < r.len-k at u
    change j < r.len-k at v
    exact g.along (i:=k+i) (j:=k+j) (a:=a) (b:=b) (by omega) (by omega) (by omega)
      (by rcases e with e|e; exact .inl (by omega); exact .inr e)
  intro i u
  change i < r.len-k at u
  exact g.flip (i:=k+i) (by omega)

theorem rest_letters (r : Road) (k i n : Nat) :
    (r.rest k).letters i n = r.letters (k+i) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [letters,letters,ih]; rfl

theorem splice (l : k ≤ r.len) : r.word = (r.front k).word ++ (r.rest k).word := by
  unfold word
  rw [front_letters,rest_letters]
  simpa [Nat.add_sub_of_le l,front,rest] using letters_split r 0 k (r.len-k)

theorem grades (l : k ≤ r.len) :
    (r.front k).grade + (r.rest k).grade = r.grade + 2*r.base k := by
  unfold grade
  rw [splice l,turn_app]
  change r.base 0 + _ + r.base k + (r.base (k+0) + _ + r.base (k+(r.len-k))) = _
  rw [Nat.add_zero,Nat.add_sub_of_le l]
  omega

theorem extremal (l : 1 < r.len) : ∃ k, 0 < k ∧ k < r.len ∧ r.maximal k := by
  obtain ⟨i,h,w⟩ := minimum (fun j => r.lo (j+1)) (show 0 < r.len-1 by omega)
  refine ⟨i+1,by omega,by omega,?_⟩
  intro j a b c
  have e := w (j-1) (by omega)
  rw [Nat.sub_add_cancel a] at e
  exact Nat.not_lt_of_le e c.1

theorem Visible.rightPart (v : r.Visible) (l : 0 < k) (m : k < r.len)
    (a : r.maximal k) : (r.rest k).Visible := by
  constructor
  · intro i _ h e
    change i < r.len-k at h
    exact a (k+i) (by omega) (by omega) e
  intro i _ h e
  change i < r.len-k at h
  change r.contains (k+i) (k+(r.len-k)) at e
  rw [Nat.add_sub_of_le (Nat.le_of_lt m)] at e
  exact v.right (k+i) (by omega) (by omega) e

theorem toLeaf (b : r.leaf r.len) (l : 0 < k) (m : k < r.len)
    (a : r.maximal k) : (r.rest k).root 0 ∧ (r.rest k).leaf (r.rest k).len := by
  constructor
  · intro i h e
    change i ≤ r.len-k at h
    change r.contains (k+i) k at e
    by_cases z : k+i = r.len
    · rw [z] at e
      exact b _ (Nat.le_of_lt m) e
    exact a (k+i) (by omega) (by omega) e
  intro i h e
  change i ≤ r.len-k at h
  change r.contains (k+(r.len-k)) (k+i) at e
  rw [Nat.add_sub_of_le (Nat.le_of_lt m)] at e
  exact b _ (by omega) e

def passage (r : Road) := r.pad 0 ++ r.word
def capEnd (r : Road) := r.passage ++ [3]

theorem toOpen {r : Road} : r.Opening ↔ Upper r.passage := by
  simp only [Opening,passage,pad]
  split <;> rfl

theorem joinOpen (m : k ≤ r.len) (b : Upper (r.rest k).passage)
    (s : if r.dir k then Upper (r.front k).passage else Upper (r.front k).capEnd) :
    Upper r.passage := by
  have p : r.passage = (r.front k).passage ++ (r.rest k).word := by
    rw [passage,splice m,← List.append_assoc]; rfl
  rw [p]
  cases h : r.dir k with
  | true =>
    rw [if_pos h] at s
    exact s.join (by simpa [passage,pad,rest,h] using b)
  | false =>
    rw [if_neg (by rw [h]; decide)] at s
    have t : Upper (2::(r.rest k).word) := by simpa [passage,pad,rest,h] using b
    exact (s.join t).peel (by
      simpa [capEnd] using (Erase.rc (x:=[])).pad (r.front k).passage (r.rest k).word)

end Morgan.Bank.Road
