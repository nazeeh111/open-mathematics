import ExitOrder
import TurnExchange

/-! Two turns incident to the same outside column give adjacent gates.
An extra gate forces a paired visit at one of them, distinguishing labels. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}

variable {M P : SetN} {K n o u v : Nat} {w' : Order} {r z' : Bool}

theorem maximal (e : q.child q.n x) : ¬q.above y x := by
  intro t
  rcases e.upper t with d|d
  · exact Nat.ne_of_lt t.top.lt d
  exact q.noRoot d.bot

theorem at_top (g : q.gate x) (e : ∀ y, ¬q.above y x) : q.child q.n x :=
  ⟨g,(q.parentSpec' x).resolve_right (e _)⟩

theorem Inward.first (a : q.Inward x) : q.child q.n x := by
  apply at_top a.gate
  intro y t
  rcases a.dominates t.top t.page.symm with e|e
  · exact t.ne e.symm
  exact t.rev e

theorem top_read (e : q.child q.n x) (v : q.visit i j) :
    q.label x i j=incident i j x := by
  rw [label_read v,mark_path,path,no.mpr (maximal e),no.mpr (maximal e)]
  simp

theorem extra_left (g : q.gate x) (d : q.B x) (e : q.gate y) (l : y<x) :
    ∃ k, q.visit k x := by
  have h : ∃ j, j<x ∧ ¬q.B j := by
    by_cases b : q.B y
    · have a : ¬q.B (y+1) := fun z => e.change (iff_of_true b z)
      have n : y+1≠x := fun t => a (t.symm ▸ d)
      exact ⟨y+1,by omega,a⟩
    exact ⟨y,l,b⟩
  obtain ⟨k,⟨a,b⟩,u⟩ := maxBy (n:=x) (fun j => j) (fun _ v => Nat.le_of_lt v.1) h
  refine ⟨k,a,g.lt,b,fun t => g.change (iff_of_true d t),?_⟩
  intro z p t
  by_cases m : z=x
  · rwa [m]
  exact Classical.byContradiction fun c => Nat.not_le_of_lt p (u z ⟨by omega,c⟩)

theorem extra_right (g : q.gate x) (d : ¬q.B x) (e : q.gate y) (l : x<y) :
    ∃ k, q.visit x k := by
  have t : q.B (x+1) := Classical.byContradiction fun f => g.change (iff_of_false d f)
  have h : ∃ j, x<j ∧ j≤y ∧ ¬q.B (j+1) := by
    by_cases b : q.B y
    · exact ⟨y,l,by omega,fun u => e.change (iff_of_true b u)⟩
    have ne : y≠x+1 := fun z => b (z.symm ▸ t)
    exact ⟨y-1,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩
  obtain ⟨k,⟨a,b,f⟩,u⟩ := minNat h
  refine ⟨k,a,Nat.lt_of_le_of_lt b e.lt,d,f,?_⟩
  intro z p r
  by_cases m : z=x+1
  · rwa [m]
  exact Classical.byContradiction fun c => Nat.not_le_of_lt
    (show z-1<k by omega) (u (z-1) ⟨by omega,by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩)

theorem label_left (a : q.child q.n x) (b : q.child q.n y) (_l : x<y)
    (e : q.label x=q.label y) (d : q.B x) (u : ¬q.B y)
    (m : y=x+1) (g : q.gate z) (s : z≠x) (t : z≠y) : False := by
  by_cases h : z<x
  · obtain ⟨i,v⟩ := extra_left a.1 d g h
    have eq := congrFun (congrFun e i) x
    have := v.lt
    rw [top_read a v,top_read b v,incident,incident,
      no.mpr (show i≠x by omega),no.mpr (show i≠y by omega),
      yes.mpr (Eq.refl x),no.mpr (show x≠y by omega)] at eq
    contradiction
  obtain ⟨i,v⟩ := extra_right b.1 u g (by omega)
  have eq := congrFun (congrFun e y) i
  have := v.lt
  rw [top_read a v,top_read b v,incident,incident,
    no.mpr (show i≠x by omega),no.mpr (show i≠y by omega),
    yes.mpr (Eq.refl y),no.mpr (show y≠x by omega)] at eq
  contradiction

theorem adjacent (_a : q.gate x) (_b : q.gate y) (d : q.out x=q.out y) (l : x<y) :
    q.B x ∧ ¬q.B y ∧ y=x+1 := by
  unfold Zone.out away at d
  split at d <;> split at d <;> first | omega | exact ⟨by assumption,by assumption,by omega⟩

theorem different_label (a : q.Inward x) (b : q.Inward y) (o : q.out x=q.out y)
    (n : x≠y) (r : q.branch x) : q.label x≠q.label y := by
  intro e
  obtain ⟨z,_,c,_⟩ := r
  have d := (c.edge a.gate).ne.symm
  have t : z≠y := fun g => maximal b.first (g ▸ c.edge a.gate)
  by_cases l : x<y
  · obtain ⟨v,w,k⟩ := adjacent a.gate b.gate o l
    exact label_left a.first b.first l e v w k c.1 d t
  have u : y<x := by omega
  obtain ⟨v,w,k⟩ := adjacent b.gate a.gate o.symm u
  exact label_left b.first a.first u e.symm v w k c.1 t d

#print axioms different_label

end Zone
end

end Ribbon
