import EscapeEvent

/-! If a slice is closed under paired visits, lift it to columns. The
selected gates are exactly the edges separating moved and fixed columns. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}


variable {P M : SetN}

def run (q : Zone) (i j : Nat) := ∀ k, min i j≤k → k≤max i j → q.B k

theorem run.rev (r : q.run i j) : q.run j i := by
  intro k a b
  exact r k (by omega) (by omega)

theorem run.right (r : q.run i j) : q.B j := r j (by omega) (by omega)

theorem run.extend (r : q.run i j) (e : Edge q.n p j k) (b : q.B k) : q.run i k := by
  intro s l t
  have := e.step
  by_cases d : s=k
  · rwa [d]
  exact r s (by omega) (by omega)

theorem connected (a : q.gate i) (b : q.gate j) (r : q.run (q.h i) (q.h j)) (l : i<j) :
    q.visit i j := by
  have e : ¬q.B i := by
    intro f
    have w := a.change
    have h : q.h i=i := if_pos f
    rw [h] at r
    have t : j≤q.h j := by unfold Zone.h home;split <;> omega
    exact w (iff_of_true f (r (i+1) (by omega) (by omega)))
  have g : q.B j := by
    have t : q.h i≤i+1 := by unfold Zone.h home;split <;> omega
    have u : j≤q.h j := by unfold Zone.h home;split <;> omega
    exact r j (by omega) (by omega)
  refine ⟨l,b.lt,e,fun f => b.change (iff_of_true g f),?_⟩
  have x : q.h i=i+1 := if_neg e
  have y : q.h j=j := if_pos g
  rw [x,y] at r
  intro k c d
  exact r k (by omega) (by omega)

def selected (q : Zone) (P : SetN) (k : Nat) :=
  ∃ i, P i ∧ q.run (q.h i) k

structure Block (q : Zone) (P M : SetN) : Prop where
  gate : ∀ {i}, P i → q.gate i
  inside : ∀ {k}, M k → q.B k
  board : ∀ {i}, q.gate i → (M (q.h i) ↔ P i)
  stay : ∀ {p i j}, Edge q.n p i j → M i → q.B j → M j

theorem lift_closed (g : ∀ i, P i → q.gate i)
    (cl : ¬∃ i j, q.pair i j ∧ P i ∧ ¬P j) : q.Block P (q.selected P) := by
  refine ⟨fun p => g _ p,?_,?_,?_⟩
  · rintro _ ⟨_,_,r⟩;exact r.right
  · intro j b
    constructor
    · rintro ⟨i,p,r⟩
      by_cases e : i=j
      · rwa [← e]
      have u : q.pair i j := by
        by_cases l : i<j
        · exact .inl (connected (g i p) b r l)
        exact .inr (connected b (g i p) r.rev (by omega))
      exact Classical.byContradiction fun n => cl ⟨i,j,u,p,n⟩
    intro p
    exact ⟨j,p,fun k l r => by rw [show k=q.h j by omega];exact b.inn⟩
  rintro p i j d ⟨z,u,w⟩ y
  exact ⟨z,u,w.extend d y⟩

theorem Block.cross (f : q.Block P M) (e : Edge q.n p i j) (a : M i) (b : ¬ M j) :
    P (edge i j) ∧ q.h (edge i j)=i ∧ q.out (edge i j)=j := by
  have t : ¬q.B j := fun s => b (f.stay e a s)
  obtain ⟨k,w,v⟩ := e.gate (f.inside a) t
  refine ⟨(f.board k).mp ?_,w,v⟩
  change M (home q.B (edge i j))
  rwa [w]

theorem Block.here (f : q.Block P M) (i0 : P i) : M (q.h i) :=
  (f.board (f.gate i0)).mpr i0

theorem Block.there (f : q.Block P M) (i0 : q.gate i) : ¬M (q.out i) :=
  fun v => i0.out (f.inside v)

theorem Block.station (f : q.Block P M) (sl : q.Slice x s P) (g : q.gate x) : ¬M (q.h x) :=
  fun v => (sl.strict ((f.board g).mp v)).ne rfl

#print axioms lift_closed

end Zone
end

end Ribbon
