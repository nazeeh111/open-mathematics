import Cycles

namespace Quartic.System
variable {V E : Type} {G : System V E}

def LinearSign (G : System V E) (h : Chain E → Bool) :=
  ∀ x y, G.Even x → G.Even y → h (plus x y) = (h x ^^ h y)

theorem atAdd (G : System V E) (x y : Chain E) (v : V) :
    G.atSite (plus x y) v =
      ((G.atSite x v).1 ^^ (G.atSite y v).1,(G.atSite x v).2 ^^ (G.atSite y v).2) := by
  unfold atSite plus coords
  have swap : ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) := by decide
  exact Prod.ext (swap _ _ _ _) (swap _ _ _ _)

private theorem coordSum {L : List V} {a b : V → Bool × Bool}
    (agree : ∀ v ∈ L, a v = b v) (x : Chain E) :
    G.sum x a L = G.sum x b L := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [sum,sum,agree v (.head _),ih (fun w h => agree w (.tail v h))]

def Killed (G : System V E) (L : List V) (h : Chain E → Bool) :=
  ∀ x, G.Even x → (∀ v ∈ L, G.atSite x v = (false,false)) → h x = false

theorem kernelSpan {L : List V} {h : Chain E → Bool}
    (once : L.Nodup) (all : G.onto L) (lin : G.LinearSign h) (zeroOn : G.Killed L h) :
    G.represented L h := by
  classical
  induction L generalizing h with
  | nil => exact ⟨fun _ => (false,false), fun x ex => zeroOn x ex (by simp)⟩
  | cons v L ih =>
    obtain ⟨away,distinct⟩ := List.nodup_cons.mp once
    have takeSite (a : Bool × Bool) :
        ∃ z, G.Even z ∧ G.atSite z v = a ∧ ∀ u ∈ L, G.atSite z u = (false,false) := by
      obtain ⟨z,hz,hc⟩ := all (fun u => if u = v then a else (false,false))
      refine ⟨z,hz,by simpa using hc v (.head _),fun u hu => ?_⟩
      have ne : u ≠ v := by intro e; subst u; exact away hu
      simpa [ne] using hc u (.tail v hu)
    obtain ⟨p,ep,pv,ps⟩ := takeSite (true,false)
    obtain ⟨q,eq,qv,qs⟩ := takeSite (false,true)
    let coeff := (h q,h p)
    let rem := fun z => h z ^^ wedge coeff (G.atSite z v)
    have add : G.LinearSign rem := by
      intro x y ex ey
      unfold rem
      rw [lin x y ex ey,atAdd]
      exact (show ∀ a b c d e f i j : Bool, (a ^^ b ^^ wedge (i,j) (c ^^ e,d ^^ f)) =
        (a ^^ wedge (i,j) (c,d) ^^ (b ^^ wedge (i,j) (e,f))) by decide) _ _ _ _ _ _ _ _
    have rp : rem p = false := by simp [rem,coeff,wedge,pv]
    have rq : rem q = false := by simp [rem,coeff,wedge,qv]
    have rk : G.Killed L rem := by
      intro x ex k
      have base : ∀ z, G.Even z → G.atSite z v = (false,false) →
          (∀ u ∈ L, G.atSite z u = (false,false)) → rem z = false := by
        intro z ez a b
        have hz := zeroOn z ez (by simp only [List.forall_mem_cons]; exact ⟨a,b⟩)
        simp [rem,hz,a,wedge]
      have second : ∀ z, G.Even z → (G.atSite z v).1 = false →
          (∀ u ∈ L, G.atSite z u = (false,false)) → rem z = false := by
        intro z ez first rest
        cases es : (G.atSite z v).2
        · exact base z ez (Prod.ext first es) rest
        have t := base (plus z q) (G.plusEven ez eq) (by simp [atAdd,first,es,qv])
          (fun u hu => by simp [atAdd,rest u hu,qs u hu])
        simpa [add z q ez eq,rq] using t
      cases ef : (G.atSite x v).1
      · exact second x ex ef k
      have t := second (plus x p) (G.plusEven ex ep) (by simp [atAdd,ef,pv])
        (fun u hu => by simp [atAdd,k u hu,ps u hu])
      simpa [add x p ex ep,rp] using t
    have sur : G.onto L := by
      intro y
      obtain ⟨z,hz,hc⟩ := all y
      exact ⟨z,hz,fun u hu => hc u (.tail v hu)⟩
    obtain ⟨b,rep⟩ := ih distinct sur add rk
    let a := fun u => if u = v then coeff else b u
    refine ⟨a, ?_⟩
    intro x ex
    have same : ∀ u ∈ L, a u = b u := by
      intro u hu
      have ne : u ≠ v := by intro e; subst u; exact away hu
      simp [a,ne]
    rw [sum,coordSum same,← rep x ex,show a v = coeff by simp [a]]
    exact (show ∀ x y : Bool, x = (y ^^ (x ^^ y)) by decide) _ _

/-- At arbitrary size, a successful kernel test on a genuine graph gives
an edge partition into connected nonempty balanced cycles of degree two. -/
theorem kernelCycles {L : List V} {h : Chain E → Bool}
    (graph : G.Graph) (once : L.Nodup) (all : G.onto L)
    (lin : G.LinearSign h) (zeroOn : G.Killed L h) : G.CyclePartition h total :=
  simpleDecomposition graph all (kernelSpan once all lin zeroOn)

end Quartic.System
