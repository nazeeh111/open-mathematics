import WeaveCompose

namespace Morgan.DiskWords
open Sweep

/-- These pulses can be exposed on the same lower side. -/
def Ground (a : Pulse) := a.h=1 ∧ a.mark<2

def FlatList (x : List Pulse) := ∀ a ∈ x, Ground a

variable {a b : Pulse} {u v x y : List Pulse}

theorem Ground.ne (q : Ground a) : a.val=1 ∨ a.val= -1 := by
  simp [Pulse.val,unit,q.2,q.1,pos,sign]
  split <;> omega

theorem Ground.cancel (f : Ground a) (g : Ground b) (h : a.val ≠ b.val) :
    Together a b := by
  refine ⟨f.2,g.2,.inr ⟨by rw [f.1]; decide,?_,.inl (g.1.trans f.1.symm)⟩⟩
  intro e
  exact h (by simp [Pulse.val,f.1,g.1,e])

theorem FlatList.self (f : FlatList x) : Weave x x := by
  induction x with
  | nil => exact .nil
  | cons a x ih =>
    have m := f a (by simp)
    have v : FlatList x := fun b u => f b (by simp [u])
    exact Weave.app (.bare m.2) (ih v)

theorem FlatList.normalize (f : FlatList x) :
    ∃ y, Weave y x ∧ FlatList y ∧ ∀ a ∈ y, ∀ b ∈ y, a.val=b.val := by
  induction x with
  | nil => exact ⟨[],.nil,f,by simp⟩
  | cons a x ih =>
    have m := f a (by simp)
    obtain ⟨y,u,s,d⟩ := ih (fun b q => f b (by simp [q]))
    have z : Weave (a::y) (a::x) := Weave.app (.bare m.2) u
    cases y with
    | nil => exact ⟨[a],z,by simpa [FlatList] using m,by simp⟩
    | cons b y =>
      have g := s b (by simp)
      by_cases e : a.val=b.val
      · have k : ∀ c ∈ a::b::y, c.val=b.val := by
          intro c v
          rcases List.mem_cons.mp v with rfl|l
          · exact e
          exact d _ l _ (by simp)
        refine ⟨_,z,?_,fun c i r j => (k _ i).trans (k _ j).symm⟩
        intro c v
        rcases List.mem_cons.mp v with rfl|l
        · exact m
        exact s c l
      have t : FlatList y := fun c i => s c (by simp [i])
      have h : Weave [] [a,b] := .clasp (m.cancel g e) .nil
      exact ⟨y,(h.before t.self).trans z,t,
        fun c i r j => d _ (by simp [i]) _ (by simp [j])⟩

theorem energy_uniform (l : Int) (s : ∀ a ∈ x, a.val=l) :
    energy x = x.length*l := by
  induction x with
  | nil => simp [energy]
  | cons a x ih =>
    have h := ih (fun b w => s b (by simp [w]))
    rw [show energy (a::x)=a.val+energy x from rfl,s a (by simp),h,
      List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem FlatList.zero (f : FlatList x) (d : energy x = 0) : Weave [] x := by
  obtain ⟨y,w,b,u⟩ := f.normalize
  cases y with
  | nil => exact w
  | cons a y =>
    have m := (b a (by simp)).ne
    have q := energy_uniform (x:=a::y) a.val (fun c h => u c h a (by simp))
    rw [w.energy_eq,d,List.length_cons,Int.ofNat_succ] at q
    rcases m with m|m <;> rw [m] at q <;>
      simp only [Int.mul_neg,Int.mul_one] at q <;> omega

theorem FlatList.single (f : FlatList x) (d : energy x=a.val) (m : Ground a) :
    Weave [a] x := by
  obtain ⟨y,w,b,u⟩ := f.normalize
  have r := m.ne
  have e := w.energy_eq.trans d
  cases y with
  | nil =>
    rw [show energy []=0 from rfl] at e
    omega
  | cons c y =>
    have g := b c (by simp)
    have s := g.ne
    have q := energy_uniform (x:=c::y) c.val (fun v h => u v h c (by simp))
    rw [e,List.length_cons,Int.ofNat_succ] at q
    have k : y.length = 0 := by
      rcases s with s|s <;> rw [s] at q <;>
        simp only [Int.mul_neg,Int.mul_one] at q <;> omega
    have z := List.eq_nil_of_length_eq_zero k
    subst y
    have p : c.val = a.val := by simpa [energy] using e
    have j : c.mark = a.mark := by
      have := g.2
      have := m.2
      simp only [Pulse.val,unit,g.1,m.1,g.2,m.2,if_true,sign] at p
      change (if false then _ else _) = (if false then _ else _) at p
      simp only [Bool.false_eq_true,if_false] at p
      split at p <;> split at p <;> omega
    have t : c=a := by cases c; cases a; rw [Pulse.mk.injEq]; exact ⟨g.1.trans m.1.symm,j⟩
    rwa [t] at w

end Morgan.DiskWords
