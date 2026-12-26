import WeaveBalance

namespace Morgan.DiskWords

def upTwo (a : Pulse) : Pulse := ⟨a.h+2,a.mark⟩

variable {a b : Pulse} {u v m : List Pulse}

theorem Together.roll (t : Together a b) : Together b (upTwo a) := by
  obtain ⟨l,r,g⟩ := t
  refine ⟨r,l,?_⟩
  rcases g with ⟨h,e⟩|⟨w,d,h|h⟩
  · exact .inl ⟨by simp [upTwo,h]; omega,e.symm⟩
  · exact .inr ⟨by rw [h,w],Ne.symm d,.inr (by simp [upTwo,h])⟩
  refine .inr ⟨?_,Ne.symm d,.inl (by simp [upTwo,h])⟩
  rw [h,show a.h+2=a.h+1+1 by omega,pos_inc,pos_inc,Bool.not_not,w]

theorem Weave.fst_full (h : Weave u v) (q : u=[]) (z : v=a::m) :
    ∃ b x y, m=x++b::y ∧ Together a b ∧ Weave [] x ∧ Weave [] y := by
  induction h generalizing m with
  | nil => contradiction
  | bare => contradiction
  | @app u v t w r s ih jh =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp q
    cases v with
    | nil => exact jh rfl z
    | cons d v =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj z
      obtain ⟨b,x,y,rfl,k,l,p⟩ := ih rfl rfl
      exact ⟨b,x,y++w,by simp,k,l,p.before s⟩
  | @clasp c d x t w =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj z
    exact ⟨d,x,[],rfl,t,w,.nil⟩

theorem Weave.shiftOne (h : Weave [] (a::u)) : Weave [] (u++[upTwo a]) := by
  obtain ⟨b,x,y,rfl,k,l,p⟩ := h.fst_full rfl rfl
  simpa using l.before (Weave.clasp k.roll p)

theorem Weave.shiftBlock (h : Weave [] (u++v)) : Weave [] (v++u.map upTwo) := by
  induction u generalizing v with
  | nil => simpa using h
  | cons a u ih =>
    have g := Weave.shiftOne (a:=a) (u:=u++v) h
    rw [List.append_assoc] at g
    simpa using ih g

end Morgan.DiskWords
