import VisitBracket

/-! The two visits meet in exactly one direction. Consequently every
branch of the minimizing order has a witness to event parity. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}


theorem arms_left (g : q.gate x) (u : q.child x c)
    (p : q.weak c i) (d : ¬q.above x j) (k l : Nat) :
    q.arms i j k l x=q.down k l c := by
  unfold arms
  rw [parity.single (i:=c) (n:=q.n) (f:=fun z => flag (q.child x z) && q.both i j k l z) u.1.lt]
  · have n : ¬q.weak c j := fun t => d ((u.edge g).through t)
    unfold both down
    rw [yes.mpr u,yes.mpr p,no.mpr n];rfl
  intro z _ n
  by_cases h : q.child x z
  · have f : ¬q.weak z j := fun t => d ((h.edge g).through t)
    have a : ¬q.weak z i := fun t => n (h.only u t p)
    unfold both down
    rw [no.mpr f,no.mpr a];simp
  rw [no.mpr h];rfl

theorem event_flip (q : Zone) (i j k l x : Nat) :
    q.event j i k l x = q.event i j k l x := by
  unfold event rear arms both down back
  rw [Bool.xor_comm (flag (q.above x j))]
  congr 1
  apply parity.congr
  intro z _
  rw [Bool.xor_comm (flag (q.weak z j))]

theorem event_flip' (q : Zone) (i j k l x : Nat) :
    q.event i j l k x = q.event i j k l x := by
  unfold event rear arms both down back
  rw [Bool.xor_comm (flag (q.above x l))]
  congr 1
  apply parity.congr
  intro z _
  rw [Bool.xor_comm (flag (q.weak z l))]

theorem event_of_escape (g : q.gate x) (h : q.branch x) (e : q.Escapes x) :
    Cut.Two.ActiveBranch q x := by
  obtain ⟨i,j,k,l,c,r,w,u,p,d,a,b,f⟩ := cause_choices g h e
  have z : q.event i j k l x=true := by
    rw [event,arms_left g u p d]
    have m := (u.edge g).through p
    unfold rear back down
    rw [yes.mpr g,yes.mpr m,no.mpr d,yes.mpr a,no.mpr b]
    rcases f with f|f
    · have y : ¬q.weak c l := fun t => f ((u.edge g).through t)
      rw [no.mpr f,no.mpr y];rfl
    rw [yes.mpr f,yes.mpr ((u.edge g).through f)];rfl
  rcases r with r|r <;> rcases w with w|w
  · exact ⟨i,j,k,l,r,w,z⟩
  · exact ⟨i,j,l,k,r,w,(event_flip' ..).trans z⟩
  · exact ⟨j,i,k,l,r,w,(event_flip ..).trans z⟩
  exact ⟨j,i,l,k,r,w,(event_flip ..).trans ((event_flip' ..).trans z)⟩

#print axioms event_of_escape

end Zone
end

end Ribbon
