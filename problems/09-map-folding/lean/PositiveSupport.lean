import PulseSlope

/-! A partial matching that touches every positive marker suffices. Inside any chosen pair the odd residual levels are nondecreasing and lie in a band of width two. -/
namespace Morgan.DiskWords
open Sweep

variable {a b : Pulse} {x y z t : List Pulse} {l u k : Int}

theorem OddList.reduce (f : OddList x) (s : Slope l u x) (q : u≤l+2) :
    ∃ y, Weave y x ∧ OddList y ∧ Slope l u y ∧ ∀ a ∈ y, ∀ b ∈ y, a.val=b.val := by
  induction x generalizing l with
  | nil => exact ⟨[],.nil,f,s,by simp⟩
  | cons a x ih =>
    have m := f.first
    have w : a.width=0 := by simp [Pulse.width,m.1]
    have h : l≤a.after := by simpa [Pulse.before,Pulse.after,w] using s.1
    obtain ⟨y,p,b,z,d⟩ := ih f.drop s.2 (by omega)
    have v : Weave (a::y) (a::x) := Weave.app (.bare m.2) p
    have o : OddList (a::y) := fun c k =>
      (List.mem_cons.mp k).elim (fun e => e.symm ▸ m) (b c)
    have g : Slope l u (a::y) := ⟨s.1,z⟩
    cases y with
    | nil => exact ⟨_,v,o,g,by simp⟩
    | cons c y =>
      by_cases e : a.val=c.val
      · have k : ∀ t ∈ a::c::y, t.val=c.val := by
          intro t m
          rcases List.mem_cons.mp m with rfl|m
          · exact e
          exact d t m _ List.mem_cons_self
        exact ⟨_,v,o,g,fun x u y w => (k x u).trans (k y w).symm⟩
      have t : Weave [] [a,c] := .clasp (o.link g q e) .nil
      have y1 := z.1
      have a1 : l≤c.after := by
        simp [Pulse.after,Pulse.before,Pulse.width,b.first.1] at y1 ⊢
        exact Int.le_trans h y1
      exact ⟨y,(t.before b.drop.self).trans v,b.drop,z.2.loosen a1,
        fun r j t k => d r (List.mem_cons_of_mem _ j) t (List.mem_cons_of_mem _ k)⟩

theorem OddList.full (f : OddList x) (s : Slope l u x) (q : u≤l+2) (h : energy x=0) :
    Weave [] x := by
  obtain ⟨y,w,b,_,d⟩ := f.reduce s q
  cases y with
  | nil => exact w
  | cons a y =>
    have t := b.val (a:=a) List.mem_cons_self
    have p := energy_uniform (x:=a::y) a.val (fun c m => d c m a List.mem_cons_self)
    rw [w.energy_eq,h,List.length_cons,Int.ofNat_succ] at p
    rcases t with t|t <;> rw [t] at p <;>
      simp only [Int.mul_neg,Int.mul_one] at p <;> omega

#print axioms OddList.full

inductive Supports : List Pulse → Prop where
  | nil : Supports []
  | free {a : Pulse} : pos a.h=false → a.mark<2 → Supports [a]
  | app {x y : List Pulse} : Supports x → Supports y → Supports (x++y)
  | bind {a b : Pulse} {x : List Pulse} :
      a.mark<2 → a.mark=b.mark → b.h=a.h+1 → energy x=0 → Supports x →
      Supports (a::(x++[b]))

theorem Pulse.step (h : b.h=a.h+1) : a.before=b.after ∧ b.before=a.after+2 := by
  simp only [Pulse.before,Pulse.after,Pulse.width,h,pos_inc]
  cases pos a.h <;> simp <;> omega

theorem Supports.realize (p : Supports x) (s : Slope l u x) :
    ∃ y, Weave y x ∧ OddList y ∧ Slope l u y := by
  induction p generalizing l u with
  | nil => exact ⟨[],.nil,fun _ b => by simp at b,s⟩
  | free a m =>
    exact ⟨_,.bare m,by simpa [OddList] using And.intro a m,s⟩
  | app _ _ ih jh =>
    obtain ⟨k,t,r⟩ := slope_app.mp s
    obtain ⟨x,w,d,h⟩ := ih t
    obtain ⟨y,f,e,g⟩ := jh r
    exact ⟨_,w.app f,d.append e,slope_app.mpr ⟨k,h,g⟩⟩
  | @bind a b x m e t z _ ih =>
    obtain ⟨k,d,r⟩ := slope_app.mp s.2
    obtain ⟨y,p,o,j⟩ := ih d
    obtain ⟨v,g⟩ := Pulse.step t
    have h : k≤a.after+2 := by rw [← g]; exact r.1
    have w := (o.full j h (p.energy_eq.trans z)).trans p
    have i : l≤u := Int.le_trans s.1 (by rw [v]; exact r.2)
    exact ⟨[],.clasp ⟨m,by rwa [← e],.inl ⟨t,e⟩⟩ w,fun _ b => by simp at b,i⟩

theorem Supports.paper (p : Supports x) (s : Slope 1 1 x) :
    ∃ y, FlatList y ∧ Weave y x := by
  obtain ⟨y,w,o,j⟩ := p.realize s
  refine ⟨y,fun a m => ?_,w⟩
  have h := o.in_range j m
  exact ⟨by omega,(o a m).2⟩

#print axioms Supports.paper

end Morgan.DiskWords
