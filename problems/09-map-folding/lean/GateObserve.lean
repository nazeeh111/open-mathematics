import WallOrder

/-! A step can leave the interior of an arm only for its mate.
The symmetric difference proof applies to rays and turns alike. -/
namespace Ribbon

variable {n i j k l x y z u v p a b c d : Nat} {w : Order}

theorem Edge.distinct (e : Edge n p i j) (d : Edge n p k l) (x : edge i j≠edge k l) :
    i≠k ∧ i≠l ∧ j≠k ∧ j≠l := by
  have := e.step;have := d.step
  unfold edge at x
  omega

theorem Edge.away (e : Edge n p i j) (d : Edge n p k l) (ik : i≠k) (il : i≠l) :
    edge i j ≠ edge k l := by
  have := e.either;have := d.either;omega

theorem mid.cut (a0 : a≠z) (b0 : b≠z) : mid a b z ↔ ¬(a<z ↔ b<z) := by
  unfold mid;omega

private theorem toggle (a b c d x : Nat) (a0 : a≠x) (b0 : b≠x) (c0 : c≠x) (d0 : d≠x) :
    (mid a b x ↔ mid c d x) ↔ (mid a c x ↔ mid b d x) := by
  rw [mid.cut a0 b0,mid.cut c0 d0,mid.cut a0 c0,mid.cut b0 d0]
  by_cases aa : a<x <;> by_cases bb : b<x <;> by_cases cc : c<x <;> simp [aa,bb,cc]

theorem Legal.cross (h : Legal n w) (e : Edge n p i j) (d : Edge n p k l)
    (ne : edge i j≠edge k l) :
    (encl w i k ↔ encl w j k) ↔ (encl w i l ↔ encl w j l) := by
  obtain ⟨a,b,c,f⟩ := e.distinct d ne
  have t (s : Nat) (z : s≤n) (x : i≠s) (y : j≠s) :
      (encl w i s ↔ encl w j s) ↔
      (mid (w i false) (w j false) (w s false) ↔ mid (w i true) (w j true) (w s false)) := by
    rw [← h.inside e.left z false,← h.inside e.right z false]
    exact toggle _ _ _ _ _ (h.ne e.left z (.inl x)) (h.ne e.left z (.inl x))
      (h.ne e.right z (.inl y)) (h.ne e.right z (.inl y))
  have q (r : Bool) : mid (w i r) (w j r) (w k false) ↔ mid (w i r) (w j r) (w l false) :=
    h.parallel e d (.inl ne)
  rw [t k d.left a c,t l d.right b f,q false,q true]

theorem Legal.mate_ray (h : Legal n w) (e : Edge n p i j) (d : Edge n p k l)
    (s : sep w i j) (a : encl w i k) (b : ¬encl w i l) : encl w j l := by
  have u := d.away e a.ne.symm (fun z => s.out (z ▸ a))
  apply Classical.byContradiction
  intro q
  exact s.exc a (((h.cross e d (Ne.symm u)).mpr ⟨fun z => False.elim (b z),
    fun z => False.elim (q z)⟩).mp a)

theorem Legal.mate_out (h : Legal n w) (e : Edge n p i j) (d : Edge n p k l)
    (s : encl w j i) (a : encl w i k) (b : ¬encl w i l) : ¬encl w j l := by
  have u := d.away e a.ne.symm (fun z => s.asymm (z ▸ a))
  intro q
  exact b (((h.cross e d (Ne.symm u)).mp ⟨fun _ => s.trans a,fun _ => a⟩).mpr q)

theorem Legal.mate_in (h : Legal n w) (e : Edge n p i j) (d : Edge n p k l)
    (s : encl w i j) (a : encl w i k) (b : ¬encl w i l) : encl w j k ∨ j=k := by
  by_cases c : j=k
  · exact .inr c
  have u := d.away e a.ne.symm (Ne.symm c)
  exact .inl (((h.cross e d (Ne.symm u)).mpr ⟨fun z => False.elim (b z),
    fun z => False.elim (b (s.trans z))⟩).mp a)

def ray (w : Order) (i : Nat) := sep w i (i+1)
def spans (w : Order) (i k : Nat) :=
  (encl w i k ∧ encl w (i+1) (k+1)) ∨
  (encl w i (k+1) ∧ encl w (i+1) k)
def split (w : Order) (i k : Nat) := i%2=k%2 ∧ spans w i k

def Clear (n : Nat) (w : Order) :=
  ∀ p i j, p<n → ray w p → i<n → j<n → split w p i → split w p j →
    i=j ∨ split w i j ∨ split w j i

theorem split.child (s : split w i j) (r : ray w i) : ray w j := by
  rcases s.2 with ⟨a,b⟩|⟨a,b⟩
  · exact (((sep.ins r a).rev.ins b).rev)
  exact (sep.ins r a).rev.ins b

theorem split.trans (s : split w i j) (t : split w j k) : split w i k := by
  refine ⟨s.1.trans t.1,?_⟩
  rcases s.2 with ⟨a,b⟩|⟨a,b⟩ <;> rcases t.2 with ⟨c,d⟩|⟨c,d⟩
  · exact .inl ⟨a.trans c,b.trans d⟩
  · exact .inr ⟨a.trans c,b.trans d⟩
  · exact .inr ⟨a.trans d,b.trans c⟩
  exact .inl ⟨a.trans d,b.trans c⟩

theorem split.not_self (s : split w i i) : False :=
  s.2.elim (fun a => a.1.ne rfl) (fun a => a.1.asymm a.2)

theorem Edge.split_iff (e : Edge n p i j) (d : Edge n p k l) :
    split w (edge i j) (edge k l) ↔
    (encl w i k ∧ encl w j l) ∨ (encl w i l ∧ encl w j k) := by
  rw [split,← e.page,← d.page,eq_self_iff_true,true_and,spans]
  rcases e.either with ⟨x,y⟩|⟨x,y⟩ <;>
    rcases d.either with ⟨z,t⟩|⟨z,t⟩ <;>
    rw [← y,← t,← x,← z] <;> simp only [and_comm,or_comm]

theorem Edge.ray (e : Edge n p i j) : Ribbon.ray w (edge i j) ↔ sep w i j := by
  unfold Ribbon.ray
  rcases e.either with ⟨x,y⟩|⟨x,y⟩ <;> rw [← y,← x]
  exact ⟨sep.rev,sep.rev⟩

end Ribbon
