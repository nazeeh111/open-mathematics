import PairParity
import Reconnect

namespace Removal.Pairs

def rows (b : Bool) : List (Edge V) :=
  (List.finRange 5).map (fun i => ends (if b then 1 else 0,i))

def matching : List (Edge V) :=
  (List.finRange 5).map (fun i => ((false,i),(true,i)))

theorem geometry : G.edges.map ends = rows false ++ rows true ++ matching ++ matching := by rfl

private theorem five (a b c d e : V) (x : Shore V)
    (small : cut x [(a,b),(b,c),(c,d),(d,e),(e,a)] < 2) :
    x b = x a ∧ x c = x a ∧ x d = x a ∧ x e = x a := by
  simp only [cut,cost] at small
  revert small
  cases x a <;> cases x b <;> cases x c <;> cases x d <;> cases x e <;> decide

private theorem equalRow (x : Shore V) (b : Bool)
    (small : cut x (rows b) < 2) (i : Fin 5) : x (b,i) = x (b,0) := by
  have fin : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  cases b
  · have h := five (false,0) (false,1) (false,2) (false,3) (false,4) x small
    rcases fin i with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · have t : cut x (rows true) = cut x [((true,0),(true,2)),((true,2),(true,4)),
          ((true,4),(true,1)),((true,1),(true,3)),((true,3),(true,0))] := by
      change cut x [((true,0),(true,2)),((true,1),(true,3)),((true,2),(true,4)),
          ((true,3),(true,0)),((true,4),(true,1))] = _
      simp only [cut]
      omega
    rw [t] at small
    have h := five (true,0) (true,2) (true,4) (true,1) (true,3) x small
    rcases fin i with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact h.2.2.1
    · exact h.1
    · exact h.2.2.2
    · exact h.2.1

private theorem zeroCross (x : Shore V) (small : cut x matching = 0) (i : Fin 5) :
    x (false,i) = x (true,i) := by
  have h (e : Edge V) (l : List (Edge V)) (mem : e ∈ l) (h0 : cut x l = 0) : x e.1 = x e.2 := by
    induction l with
    | nil => simp at mem
    | cons f L ih =>
      rw [cut,Nat.add_eq_zero_iff] at h0
      rcases List.mem_cons.mp mem with rfl|p
      · simpa [cost] using h0.1
      · exact ih p h0.2
  exact h ((false,i),(true,i)) matching (by simp [matching]) small

private theorem distinctRows (x : Shore V)
    (a : cut x (rows false) < 2) (b : cut x (rows true) < 2)
    (ne : x (false,0) ≠ x (true,0)) : cut x matching = 5 := by
  change cut x [((false,0),(true,0)),((false,1),(true,1)),((false,2),(true,2)),
    ((false,3),(true,3)),((false,4),(true,4))] = 5
  simp only [cut,cost, equalRow x false a, equalRow x true b, ne, ↓reduceIte]

theorem fourConnected : Four (G.edges.map ends) := by
  intro x proper
  rw [geometry,cut_append,cut_append,cut_append]
  by_cases p : cut x (rows false) < 2 ∧ cut x (rows true) < 2
  · have ne : x (false,0) ≠ x (true,0) := by
      intro eq
      have same : ∀ v, x v = x (true,0) := by
        rintro ⟨b,i⟩
        cases b
        · exact (equalRow x false p.1 i).trans eq
        · exact equalRow x true p.2 i
      obtain ⟨u,v,n⟩ := proper
      exact n ((same u).trans (same v).symm)
    have := distinctRows x p.1 p.2 ne
    omega
  · by_cases q : cut x matching = 0
    · have eq := zeroCross x q
      have big (b : Bool) : 2 ≤ cut x (rows b) := by
        apply Classical.byContradiction
        intro h
        have same : ∀ v, x v = x (b,0) := by
          rintro ⟨c,i⟩
          have s := equalRow x b (by omega) i
          suffices e : x (c,i) = x (b,i) from e.trans s
          cases c <;> cases b
          · rfl
          · exact eq i
          · exact (eq i).symm
          · rfl
        obtain ⟨u,v,n⟩ := proper
        exact n ((same u).trans (same v).symm)
      have := big true
      have := big false
      omega
    · omega

end Removal.Pairs
