import EdgeMap

/-! The usual six-square cube net, through the complete directed-edge interface.
    The horizontal belt has four squares, with the other two attached to
    the second square above and below. The rim starts at the lower left
    corner of the belt, heading east. -/
namespace Nets.Grid.Cube
open Rim
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

def d : Box := ⟨1,1,1⟩
def rim (s : Int) : Fin 14 := ⟨(s%14).toNat,by omega⟩
def values : List Int := [0,1,0,1,2,1,1,2,3,3,2,3,4,3]
def acc (s : Int) : Int := 4*(s/14)+values[(s%14).toNat]?.getD 0
def w (s : Int) := acc (s+1)-acc s
def V (i : Fin 14) : Pt :=
  ([⟨0,0,0⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,0,1⟩] : List Pt)[i.val]?.getD origin
def src (i : Nat) : Fin 14 :=
  ([0,1,12,13,1,4,9,12,4,5,8,9,5,6,7,8,2,3,4,1,12,9,10,11] : List (Fin 14))[i]?.getD 0
def dst (i : Nat) : Fin 14 :=
  ([1,12,13,0,4,9,12,1,5,8,9,4,6,7,8,5,3,4,1,2,9,10,11,12] : List (Fin 14))[i]?.getD 0

theorem full (s : Int) : acc (s+14)-acc s=4 := by
  unfold acc
  rw [← Int.emod_eq_add_self_emod (a:=s) (b:=14)]
  omega

theorem turnAt (s : Int) : w s = w (rim s).val := by
  simp only [w,acc,rim]
  rw [show (↑(s%14).toNat:Int)=s%14 by omega,
    Int.emod_add_emod,
    show s%14%14=s%14 by omega]
  omega

theorem advance (s : Int) : rim (s+1) = rim (↑(rim s).val+1) := by
  apply Fin.ext
  simp only [rim]
  omega

theorem period (s : Int) : rim (s+14)=rim s := by
  apply Fin.ext
  simp only [rim]
  omega

def S : Paper where
  area := 6
  P := 14
  pos := by decide
  w := w
  F := acc
  hf := fun t => by unfold w; omega
  turn := full
  V := Fin 14
  rim := rim
  periodic := period
  edge a b := ∃ i : Fin 24, src i=a ∧ dst i=b

theorem inject (s : Int) (i j : Nat) (a : i<14) (b : j<14)
    (h : rim (s+i)=rim (s+j)) : i=j := by
  have e := congrArg Fin.val h
  simp only [rim] at e
  have c : (s+i)%14=(s+j)%14 := by omega
  have d := Int.emod_add_cancel_left.mp c
  omega

theorem allRim (s : Int) (x : Fin 14) :
    ∃ i : Nat, i<14 ∧ rim (s+i)=x := by
  let i := ((x.val:Int)-s)%14
  have e : i=((x.val:Int)-s)%14 := rfl
  refine ⟨i.toNat,by omega,?_⟩
  apply Fin.ext
  simp only [rim]
  omega

theorem rotate (f : Int → Int) (s : Int) (n : Nat) :
    tally n (fun i => f (s+1+i)) = tally n (fun i => f (s+i)) + f (s+n)-f s := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,tally,ih,show s+↑(n+1:Nat)=s+1+n by omega]
    omega

theorem same (K : Int → Int) (h : ∀ t, K (t+1)=K t) (s : Int) :
    K s=K 0 := by
  cases s with
  | ofNat n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change K (Int.ofNat n+1)=K 0
      exact (h (Int.ofNat n)).trans ih
  | negSucc n =>
    induction n with
    | zero => exact (h (-1)).symm
    | succ n ih =>
      have u := h (Int.negSucc (n+1))
      rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega] at u
      exact u.symm.trans ih

theorem atZero (n : Nat) (f : Int → Int) (rep : ∀ s, f (s+n) = f s) (s : Int) :
    tally n (fun i => f (s+i))=tally n (fun i => f (0+i)) := by
  apply same (fun t => tally n (fun i => f (t+i))) _ s
  intro t
  have k := rotate f t n
  rw [rep,Int.add_sub_cancel] at k
  exact k

theorem quadrants (s : Int) (a : Fin 14 → Int) :
    tally 24 (fun i => a (src i))=tally 14 (fun i => (2-w (s+i))*a (rim (s+i))) := by
  let f := fun i => (2-w i)*a (rim i)
  have per : ∀ t, f (t+14)=f t := by
    intro t
    have p := period t
    have e : w (t+14)=w t := by rw [turnAt (t+14),p,← turnAt t]
    unfold f;rw [p,e]
  change _ = tally 14 (fun i => f (s+i))
  rw [atZero 14 f per s]
  change (((((((((((((((((((((((((0:Int)+a 0)+a 1)+a 12)+a 13)+a 1)+a 4)+a 9)+a 12)+a 4)+a 5)+a 8)+a 9)+a 5)+a 6)+a 7)+a 8)+a 2)+a 3)+a 4)+a 1)+a 12)+a 9)+a 10)+a 11) =
    (((((((((((((((0:Int)+(1 * a 0))+(3 * a 1))+(1 * a 2))+(1 * a 3))+(3 * a 4))+(2 * a 5))+(1 * a 6))+(1 * a 7))+(2 * a 8))+(3 * a 9))+(1 * a 10))+(1 * a 11))+(3 * a 12))+(1 * a 13))
  omega

local instance (p : Fin 24 → Prop) [DecidablePred p] : Decidable (∃ i, p i) :=
  decidable_of_iff (¬ ∀ i, ¬ p i) (by
    constructor
    · intro h
      exact Classical.byContradiction (fun no => h (fun i hi => no ⟨i,hi⟩))
    · rintro ⟨i,hi⟩ k
      exact k i hi)

theorem occurs (s : Int) (i : Nat) :
    ∃ j, j<24 ∧ src j=rim (s+i) ∧ dst j=rim (s+↑(i+1:Nat)) := by
  have h : ∀ v : Fin 14, ∃ j : Fin 24, src j=v ∧ dst j=rim (v.val+1) := by decide +kernel
  obtain ⟨j,a,b⟩ := h (rim (s+i))
  rw [show s+↑(i+1:Nat)=s+i+1 by omega,advance]
  exact ⟨j,j.isLt,a,b⟩

theorem free (s : Int) (i j : Nat) (e : j<24)
    (k : src j=rim (s+↑(i+1:Nat))) : dst j≠rim (s+i) := by
  have h : ∀ (v : Fin 14) (j : Fin 24), src j=rim (v.val+1) → dst j≠v := by decide +kernel
  rw [show s+↑(i+1:Nat)=s+i+1 by omega,advance] at k
  exact h (rim (s+i)) ⟨j,e⟩ k

theorem cases (s : Int) (i : Nat) (h : i<24) :
    (∃ j : Nat, j<14 ∧ src i=rim (s+j) ∧ dst i=rim (s+↑(j+1:Nat))) ∨
    (∃ j, j<24 ∧ src j=dst i ∧ dst j=src i) := by
  have a : ∀ i : Fin 24, dst i=rim ((src i).val+1) ∨
      ∃ j : Fin 24, src j=dst i ∧ dst j=src i := by decide +kernel
  rcases a ⟨i,h⟩ with e|⟨j,x,y⟩
  · obtain ⟨z,t,v⟩ := allRim s (src i)
    refine Or.inl ⟨z,t,v.symm,?_⟩
    rw [show s+↑(z+1:Nat)=s+z+1 by omega, advance, v]
    exact e
  · exact Or.inr ⟨j,j.isLt,x,y⟩

def A : Patch S where
  n := 24
  src := src
  dst := dst
  inner := 0
  core := fun _ => (0:Fin 14)
  edge := fun i h => ⟨⟨i,h⟩,rfl,rfl⟩
  simple := inject
  turn := by
    intro i
    have h : ∀ j : Fin 14, -1 ≤ w j ∧ w j ≤ 1 := by decide +kernel
    change -1 ≤ w i ∧ w i ≤ 1
    rw [turnAt]; exact h _
  occurs := fun s i _ => occurs s i
  free := fun s i j _ => free s i j
  cases := cases
  interior := fun s x h => (h (allRim s x)).elim
  quadrants := by
    intro s a
    rw [tally,Int.mul_zero,Int.add_zero]
    exact quadrants s a

instance (p q : Pt) : Decidable (unitEdge d p q) := by
  unfold unitEdge inBox stepX stepY stepZ nextTo
  infer_instance
instance (p : Pt) : Decidable (surface d p) := by
  unfold surface inBox
  infer_instance

def pt (i j k : Fin 2) : Pt := ⟨i,j,k⟩

theorem cubeNet : EdgeMap A d V := by
  constructor
  · unfold Sorted;decide
  · decide
  · have h : ∀ i : Fin 14, surface d (V i) := by decide +kernel
    exact h
  · have h : ∀ i : Fin 24, unitEdge d (V (src i)) (V (dst i)) := by decide +kernel
    rintro _ _ ⟨i,rfl,rfl⟩
    exact h i
  · have h : ∀ i j : Fin 24, V (src i)=V (src j) → V (dst i)=V (dst j) → i=j :=
      by decide +kernel
    intro i j a b p q
    exact congrArg Fin.val (h ⟨i,a⟩ ⟨j,b⟩ p q)
  · have h : ∀ i j k u v w : Fin 2, unitEdge d (pt i j k) (pt u v w) →
        ∃ z : Fin 24, V (src z)=pt i j k ∧ V (dst z)=pt u v w := by decide +kernel
    rintro ⟨i,j,k⟩ ⟨u,v,w⟩ e
    have a := e.1
    have b := e.2.1
    simp only [inBox,d] at a b
    obtain ⟨z,t,r⟩ := h ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
      ⟨u,by omega⟩ ⟨v,by omega⟩ ⟨w,by omega⟩ e
    exact ⟨z,z.isLt,t,r⟩

example : Net S A ⟨1,1,1⟩ := ⟨V,cubeNet⟩
#print axioms cubeNet
end Nets.Grid.Cube
