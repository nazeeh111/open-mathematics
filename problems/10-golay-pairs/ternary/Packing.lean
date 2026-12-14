import NoCover
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-! Distinct unoccupied positions in a packing, over any abelian group. -/
namespace GolayTile
variable {G I : Type*} [AddCommGroup G] {φ : P →+ G} {S : List P}
set_option maxHeartbeats 4000000
set_option Elab.async false

def value (t : G) (b : Bool) (φ : P →+ G) (v : P) : G :=
  t + (if b then -(φ v) else φ v)

/-- The index i labels a copy, and u labels a site of the fixed list S.
Injectivity includes distinctness of the sites in each image. -/
structure Packing (S : List P) (φ : P →+ G) (I : Type*) where
  tr : I → G
  neg : I → Bool
  unique : ∀ i j : I, ∀ u ∈ S, ∀ v ∈ S,
    value (tr i) (neg i) φ u = value (tr j) (neg j) φ v → i=j ∧ u=v

namespace Packing
variable (p : Packing S φ I)
def put (i : I) (u : P) : G := value (p.tr i) (p.neg i) φ u
def covers (x : G) : Prop := ∃ j : I, ∃ u ∈ S, p.put j u=x

lemma move (i j : I) (a b : P) (e : p.put i a=p.put j b) (v : P) :
    p.put i (a + step (p.neg i ^^ p.neg j) b v)=p.put j v := by
  have q : p.put i (a + step (p.neg i ^^ p.neg j) b v) - p.put i a =
      p.put j v - p.put j b := by
    unfold put value
    cases p.neg i <;> cases p.neg j <;> simp [step] <;> abel
  rw [e] at q
  exact sub_left_injective q

def full (i : I) (D : List P) : Prop :=
  ∀ a ∈ D, ∀ j : I, ∀ u ∈ S, p.put i a = p.put j u →
    ∀ v ∈ S, a + step (p.neg i ^^ p.neg j) u v ∈ D

lemma initial (i : I) : p.full i S := by
  intro a ha j u hu eq v hv
  rcases p.unique i j a ha u hu eq with ⟨rfl,rfl⟩
  cases p.neg i <;> simpa [step] using hv

lemma hole (i : I) {D H : List P} (hD : p.full i D) (cert : fail S D H=true) :
    ∃ x ∈ H, ¬p.covers (p.put i x) := by
  induction H generalizing D with
  | nil => simp [fail] at cert
  | cons h hs ih =>
    rw [fail,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
    by_cases covered : p.covers (p.put i h)
    · obtain ⟨j,u,hu,e⟩:=covered
      have t:=cert.2 u hu
      rw [List.all_eq_true] at t
      have z:=t (p.neg i ^^ p.neg j) (by cases p.neg i ^^ p.neg j <;> simp)
      rw [Bool.or_eq_true] at z
      have placement:=p.move i j h u e.symm
      rcases z with bad|ok
      · rw [meets,List.any_eq_true] at bad
        obtain ⟨x,hx,hit⟩:=bad
        obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
        have b:=hD _ (of_decide_eq_true hit) j v hv (placement v) u hu
        have f (r : Bool) : h+step r u v+step r v u=h := by
          cases r <;> simp [step] <;> abel
        exact False.elim (cert.1 (by rwa [f] at b))
      have bigger : p.full i (stamps S h u (p.neg i ^^ p.neg j) ++ D) := by
        intro a ha k b hb eq v hv
        rcases List.mem_append.mp ha with left|right
        · obtain ⟨w,hw,rfl⟩:=List.mem_map.mp left
          have collision : p.put j w=p.put k b := (placement w).symm.trans eq
          obtain ⟨rfl,rfl⟩:=p.unique j k w hw b hb collision
          apply List.mem_append.mpr
          left
          apply List.mem_map.mpr
          refine ⟨v,hv,?_⟩
          generalize (p.neg i ^^ p.neg j) = r
          cases r <;> simp [step] <;> abel
        exact List.mem_append.mpr (Or.inr (hD a right k b hb eq v hv))
      obtain ⟨x,hx,t⟩:=ih bigger ok
      exact ⟨x,List.mem_cons_of_mem _ hx,t⟩
    exact ⟨h,List.mem_cons_self,covered⟩

end Packing

def separate (S H : List P) : Bool :=
  H.all (fun x => H.all (fun y =>
    S.any (fun a => S.any (fun b => decide (x-y=a-b))) &&
    S.any (fun a => S.any (fun b => decide (x+y=a+b)))))

lemma distinct {H : List P} (sep : separate S H=true)
    (p : Packing S φ I) (i j : I) (x y : P) (hx : x∈H) (hy : y∈H)
    (eq : p.put i x=p.put j y) : i=j := by
  rw [separate,List.all_eq_true] at sep
  have q:=sep x hx
  rw [List.all_eq_true] at q
  have q:=q y hy
  rw [Bool.and_eq_true] at q
  have c : ∃ a ∈ S, ∃ b ∈ S, x + step (p.neg i ^^ p.neg j) y b = a := by
    cases t : (p.neg i ^^ p.neg j)
    · obtain ⟨a,ha,f⟩:=List.any_eq_true.mp q.1
      obtain ⟨b,hb,g⟩:=List.any_eq_true.mp f
      refine ⟨a,ha,b,hb,?_⟩
      have e : x-y=a-b:=of_decide_eq_true g
      simp only [step, Bool.false_eq_true,if_false]
      calc
        _ = (x-y)+b := by abel
        _ = a := by rw [e]; abel
    · obtain ⟨a,ha,f⟩:=List.any_eq_true.mp q.2
      obtain ⟨b,hb,g⟩:=List.any_eq_true.mp f
      refine ⟨a,ha,b,hb,?_⟩
      have e : x+y=a+b := of_decide_eq_true g
      calc
        _ = x+y-b := by simp [step]; abel
        _ = a := by rw [e]; abel
  obtain ⟨a,ha,b,hb,hc⟩:=c
  have e:=p.move i j x y eq b
  rw [hc] at e
  exact (p.unique i j a ha b hb e).1

/-- Count a distinct free test position for each packed copy. -/
theorem pack_bound {H : List P} (test : fail S S H=true) (sep : separate S H=true)
    [Fintype I] (p : Packing S φ I) (U : Finset G)
    (inside : ∀ i : I, ∀ u ∈ S ++ H, p.put i u ∈ U) :
    Fintype.card I * (S.toFinset.card+1) ≤ U.card := by
  classical
  have h (i : I) := p.hole i (p.initial i) test
  choose m hm free using h
  let extend (i : I) (a : Option {x // x ∈ S.toFinset}) : P :=
    match a with
    | some v => v.val
    | none => m i
  have inside' (i : I) (a : Option {x // x ∈ S.toFinset}) :
      p.put i (extend i a) ∈ U := by
    apply inside
    rw [List.mem_append]
    cases a with
    | some v => exact Or.inl (List.mem_toFinset.mp v.property)
    | none => exact Or.inr (hm i)
  let f : I × Option {x // x ∈ S.toFinset} → {x // x ∈ U} :=
    fun z => ⟨p.put z.1 (extend z.1 z.2),inside' z.1 z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have eq : p.put i (extend i a) = p.put j (extend j b) := congrArg Subtype.val e
    cases a <;> cases b
    · have ij:=distinct sep p i j (m i) (m j) (hm i) (hm j) eq
      rw [ij]
    · rename_i v
      exact False.elim (free i ⟨j,v.val,List.mem_toFinset.mp v.property,eq.symm⟩)
    · rename_i u
      exact False.elim (free j ⟨i,u.val,List.mem_toFinset.mp u.property,eq⟩)
    · rename_i u v
      have jump:=p.unique i j u.val (List.mem_toFinset.mp u.property)
        v.val (List.mem_toFinset.mp v.property) eq
      have uv : u=v := Subtype.ext jump.2
      rw [jump.1,uv]
  simpa only [Fintype.card_prod,Fintype.card_option,Fintype.card_coe] using
    Fintype.card_le_of_injective f inj

#print axioms pack_bound

#print axioms Packing.hole
#print axioms distinct
end GolayTile
