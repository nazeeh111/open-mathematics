import Finiteness

/-!
Formulation of the Kourovka question with involutions of order exactly
two. Generation means that every subgroup containing the specified
elements is the whole group. The target has arbitrary universe level.
-/

namespace UniversalInvolutionGroup

open ColourDescent

namespace GroupLaws

variable {A : Type u} (G : GroupLaws A)

/-- Order exactly two. -/
def Involution (x : A) := x ≠ G.one ∧ G.mul x x = G.one

/-- A condition only on distinct involutions suffices. -/
def PairLaw : Prop :=
  ∀ x y, G.Involution x → G.Involution y → x ≠ y →
    fourth G.mul (G.mul x y) = G.one

def Generates (s : Fin 4 → A) : Prop :=
  ∀ S : A → Prop, G.Closed S → (∀ i, S (s i)) → ∀ x, S x

def FourInvolutions (s : Fin 4 → A) : Prop :=
  (∀ i, G.Involution (s i)) ∧ G.Generates s ∧ G.PairLaw

def MarkedMap (s : Fin 4 → A) (f : G4 → A) : Prop :=
  f U.one = G.one ∧ (∀ i, f (gen i) = s i) ∧
    (∀ x y, f (U.mul x y) = G.mul (f x) (f y)) ∧
    (∀ x, f (U.inv x) = G.inv (f x))

theorem pairLaw_iff : G.PairLaw ↔
    ∀ x y, square G.mul x = G.one → square G.mul y = G.one →
      fourth G.mul (G.mul x y) = G.one := by
  have p (x : A) (hx : square G.mul x = G.one) : fourth G.mul x = G.one := by
    rw [fourth,hx]
    exact G.oneMul _
  constructor
  · intro h x y hx hy
    by_cases x1 : x = G.one
    · rw [x1,G.oneMul]
      exact p _ hy
    by_cases y1 : y = G.one
    · rw [y1,G.mulOne]
      exact p _ hx
    by_cases xy : x = y
    · rw [xy,show G.mul y y = G.one from hy]
      exact p G.one (G.oneMul _)
    exact h x y ⟨x1,hx⟩ ⟨y1,hy⟩ xy
  · intro h x y hx hy _
    exact h x y hx.2 hy.2

end GroupLaws

theorem four_witness : U.FourInvolutions gen ∧ ∀ i j : Fin 4, i ≠ j → gen i ≠ gen j := by
  refine ⟨⟨fun i => ⟨gen_ne_one i,(canonical 4).genSq i⟩,?_,
    U.pairLaw_iff.mpr (canonical 4).pair⟩,fun _ _ => g4_mark_distinct⟩
  intro S h marks
  exact induction_on_marks S h.one (fun _ i hx => h.mul hx (marks i))

theorem universal_four {A : Type u} (G : GroupLaws A) (s : Fin 4 → A)
    (h : G.FourInvolutions s) :
    ∃ f : G4 → A, G.MarkedMap s f ∧ (∀ y, ∃ x, f x = y) ∧
      (∀ g : G4 → A, G.MarkedMap s g → g = f) := by
  let N : Model 4 A := ⟨G.one,G.mul,G.inv,s,G.assoc,G.oneMul,G.mulOne,G.invMul,G.mulInv,
    fun i => (h.1 i).2,G.pairLaw_iff.mp h.2.2⟩
  refine ⟨lift N,lift_preserves N,lift_surjective N ?_,unique_lift N⟩
  apply h.2.1 (fun x => ∃ t, eval N t = x) _ (fun i => ⟨.gen i,rfl⟩)
  constructor
  · exact ⟨.one,rfl⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.mul a b,rfl⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨.inv a,rfl⟩

private theorem thin_list {A : Type u} (l : List A) :
    ∃ t : List A, t.length ≤ l.length ∧ t.Nodup ∧ ∀ x, x ∈ l → x ∈ t := by
  induction l with
  | nil => exact ⟨[], Nat.le_refl _, List.nodup_nil, fun _ h => h⟩
  | cons a l ih =>
    obtain ⟨t,le,nd,cov⟩ := ih
    by_cases ha : a ∈ t
    · refine ⟨t,Nat.le_trans le (Nat.le_succ _),nd,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact ha
      · exact cov _ mem
    · refine ⟨a::t,Nat.succ_le_succ le,List.nodup_cons.mpr ⟨ha,nd⟩,?_⟩
      intro y hy
      exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp id (cov y))

theorem involution_bound {n : Nat} (cover : ∃ l : List G4, l.length = n ∧ ∀ x, x ∈ l)
    {A : Type u} (G : GroupLaws A) (s : Fin 4 → A) (h : G.FourInvolutions s) :
    ∃ t : List A, t.length ≤ n ∧ t.Nodup ∧ ∀ y, y ∈ t := by
  obtain ⟨l,len,cov⟩ := cover
  obtain ⟨f,_,onto,_⟩ := universal_four G s h
  obtain ⟨t,le,nd,sub⟩ := thin_list (l.map f)
  rw [List.length_map,len] at le
  refine ⟨t,le,nd,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact sub _ (List.mem_map.mpr ⟨x,cov x,rfl⟩)

#print axioms four_witness
#print axioms universal_four
#print axioms involution_bound

end UniversalInvolutionGroup
