import Std

namespace Transitions.Ports

abbrev I := Fin 3
abbrev Triple := I → Bool
abbrev Offers := I → Bool → Prop
def even (t : Triple) : Prop := (t 0 ^^ t 1 ^^ t 2) = false
def flip (t : Triple) : Triple := fun i => !(t i)
def hit (A : Offers) (t : Triple) : Prop := ∃ i, A i (t i)
def coherent (A : Offers) : Prop := ∃ t, even t ∧ ∀ i, A i (t i)
def complete (A : Offers) : Prop := ∀ i, ∃ b, A i b
def covers (A : Offers) : Prop := ∀ t, even t → hit A t
def flexible (A : Offers) (D : I → Prop) : Prop :=
  ∀ i, (∀ b, A i b) ∨ ∃ j, D j ∧ j ≠ i

theorem pairSums (t : Triple) (e : even t) :
    (t 1 ^^ t 2) = t 0 ∧ (t 0 ^^ t 2) = t 1 ∧ (t 0 ^^ t 1) = t 2 := by
  exact (show ∀ a b c : Bool, (a ^^ b ^^ c) = false →
    (b ^^ c) = a ∧ (a ^^ c) = b ∧ (a ^^ b) = c by decide) _ _ _ e

theorem complement (t : Triple) (e : ¬even t) : even (flip t) := by
  exact (show ∀ a b c : Bool, ¬(a ^^ b ^^ c) = false →
    ((!a) ^^ (!b) ^^ (!c)) = false by decide) _ _ _ e

theorem differentTriple (u v : Triple) (a : even u) (b : even v) :
    ∃ i, u i = v i := by
  have claim : ∀ i j k x y z : Bool, (i ^^ j ^^ k) = false →
      (x ^^ y ^^ z) = false → i = x ∨ j = y ∨ k = z := by decide
  rcases claim (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) a b with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

theorem flipOne (t : Triple) (odd : ¬even t) (i : I) :
    even (fun j => if j = i then !(t j) else t j) := by
  have f : ∀ i : I, ∀ a b c : Bool, ¬(a ^^ b ^^ c) = false →
      ((if (0 : I) = i then !a else a) ^^ (if (1 : I) = i then !b else b) ^^
      (if (2 : I) = i then !c else c)) = false := by decide
  exact f i (t 0) (t 1) (t 2) odd

theorem criterion (A : Offers) (c : complete A) : coherent A ↔ covers A := by
  constructor
  · rintro ⟨t,e,h⟩ u hu
    obtain ⟨j,hj⟩ := differentTriple t u e hu
    exact ⟨j,hj ▸ h j⟩
  · intro cover
    let t := fun i => Classical.choose (c i)
    have ht : ∀ i, A i (t i) := fun i => Classical.choose_spec (c i)
    by_cases e : even t
    · exact ⟨t,e,ht⟩
    obtain ⟨i,hi⟩ := cover _ (complement t e)
    refine ⟨_,flipOne t e i,fun j => ?_⟩
    by_cases same : j = i
    · subst j
      simpa [flip] using hi
    · simpa only [ite_eq_right same] using ht j

def join (A B : Offers) (D F : I → Prop) : Prop :=
  (∃ i b, A i b ∧ B i b) ∨ (∃ i j, D i ∧ F j ∧ i ≠ j)

theorem common {A B : Offers} {D F : I → Prop}
    (h : coherent A) (k : covers B) : join A B D F := by
  obtain ⟨t,evenT,allT⟩ := h
  obtain ⟨i,hi⟩ := k t evenT
  exact Or.inl ⟨i,t i,allT i,hi⟩

theorem reverse {A B : Offers} {D F : I → Prop}
    (h : join B A F D) : join A B D F := by
  rcases h with ⟨i,b,hb,ha⟩|⟨i,j,fi,dj,ne⟩
  · exact Or.inl ⟨i,b,ha,hb⟩
  · exact Or.inr ⟨j,i,dj,fi,Ne.symm ne⟩

theorem disjointChoice {A : Offers} {D : I → Prop}
    (miss : ¬complete A) (f : flexible A D) : ∃ j, D j := by
  apply Classical.byContradiction
  intro none
  apply miss
  intro i
  rcases f i with all|⟨j,dj,_⟩
  · exact ⟨false,all false⟩
  · exact False.elim (none ⟨j,dj⟩)

theorem twoMiss {A B : Offers} {D F : I → Prop}
    (ma : ¬complete A) (mb : ¬complete B)
    (fa : flexible A D) (fb : flexible B F) : join A B D F := by
  obtain ⟨i,di⟩ := disjointChoice ma fa
  obtain ⟨j,fj⟩ := disjointChoice mb fb
  rcases fa j with all|⟨k,dk,ne⟩
  · rcases fb j with both|⟨k,fk,ne⟩
    · exact Or.inl ⟨j,false,all false,both false⟩
    · by_cases eq : i = j
      · exact Or.inr ⟨i,k,di,fk,eq.symm ▸ Ne.symm ne⟩
      · exact Or.inr ⟨i,j,di,fj,eq⟩
  · exact Or.inr ⟨k,j,dk,fj,ne⟩

theorem twoCovered {A B : Offers} {D F : I → Prop}
    (ca : covers A) (cb : covers B)
    (fa : ¬complete A → flexible A D) (fb : ¬complete B → flexible B F) :
    join A B D F := by
  by_cases ma : complete A
  · exact common ((criterion A ma).mpr ca) cb
  by_cases mb : complete B
  · exact reverse (common ((criterion B mb).mpr cb) ca)
  exact twoMiss ma mb (fa ma) (fb mb)

theorem failedSmoothing {A B : Offers} {D F : I → Prop}
    (i : I) (di : D i) (odd : A i true)
    (no : ¬join A B D F) : ¬(B i true ∨ ∃ j, F j ∧ j ≠ i) := by
  rintro (h|⟨j,fj,ne⟩)
  · exact no (Or.inl ⟨i,true,odd,h⟩)
  · exact no (Or.inr ⟨i,j,di,fj,Ne.symm ne⟩)

end Transitions.Ports
