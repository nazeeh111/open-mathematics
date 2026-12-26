import CapReader

/-! The two unbounded banks and their common reflex turn. -/
namespace Morgan.DiskWords
open Disk Sweep Packed

variable {o : Outline} {j z : Nat} {w : Word}

def Above (o : Outline) (j : Nat) :=
  o.pos j = true ∧ ∀ s, Budgeted o s → Free o 1 j s

theorem Upper.read (T : Turns o) (head : o.atom 1 = 2)
    (h : Upper w) (a : Arc o 2 j w) : Above o j := by
  induction h generalizing j with
  | nil =>
    cases a with
    | nil b =>
      have eq : o.pos 2 = true := by rw [T.turn (i:=1) b,head,T.neg]; rfl
      exact ⟨eq,fun _ paid => write_leaf ⟨by decide,b,by simp [eq,T.neg]⟩ head (.inl rfl) paid⟩
  | mark _ m ih =>
    obtain ⟨z,rfl,d,v⟩ := a.last
    obtain ⟨g,c⟩ := ih d
    have f := d.le
    have t := (Sweep.quiet T a.bound (show o.atom z < 2 by omega)).2.trans g
    exact ⟨t,fun _ paid => write_free ⟨by omega,a.bound,by simp [T.neg,t]⟩
      (by omega) paid (c _ (paid_zero o))⟩
  | @after w x s _ h ih =>
    obtain ⟨j,rfl,r,v⟩ := a.last
    obtain ⟨z,d,u⟩ := r.split
    obtain ⟨g,c⟩ := ih d
    have f := d.le
    have f' := u.lt h
    obtain ⟨k,b⟩ := (h.read T).1 f u g
    have t : o.pos (j+1) = true := by rw [(reflex T a.bound v).2,k]; rfl
    have bs := neg_budget (u.cost h)
    exact ⟨t,fun _ paid => write_upper_neg ⟨by omega,a.bound,by simp [T.neg,t]⟩
      T.neg bs (by omega) (by omega) v paid (.inl rfl) (c _ bs) (by simpa using b)⟩
  | before _ h ih =>
    obtain ⟨z,d,v,u⟩ := a.mid
    obtain ⟨g,c⟩ := ih d
    have f := d.le
    have f' := u.revlt h
    obtain ⟨k,b⟩ := (h.read T).2 (by omega) u (by rw [u.flip T v,g]; rfl)
    exact ⟨k,fun _ paid => write_middle_neg ⟨by omega,a.bound,by simp [T.neg,k]⟩
      T.neg paid (u.revcost h) (by omega) f' v (.inl rfl) (c _ (paid_zero o)) b⟩

def Below (o : Outline) (j : Nat) := o.pos j = false ∧ Free o 0 j 0

theorem Floor.read (T : Turns o) (e : o.pos 0 = true) (l : 2 ≤ z) (p : Below o z)
    (h : Floor w) (a : Arc o z j w) : Below o j := by
  induction h generalizing j with
  | nil => cases a; exact p
  | mark _ m ih =>
    obtain ⟨k,rfl,d,v⟩ := a.last
    obtain ⟨g,c⟩ := ih d
    have t := (Sweep.quiet T a.bound (show o.atom k < 2 by omega)).2.trans g
    exact ⟨t,write_skip_left ⟨by omega,a.bound,by simp [e,t]⟩ e (by omega) c⟩
  | after _ h ih =>
    obtain ⟨j,rfl,r,v⟩ := a.last
    obtain ⟨k,d,u⟩ := r.split
    obtain ⟨g,c⟩ := ih d
    have f := d.le
    have f' := u.revlt h
    obtain ⟨y,b⟩ := (h.read T).2 (by omega) u g
    have t : o.pos (j+1) = false := by rw [(reflex T a.bound v).2,y]; rfl
    exact ⟨t,write_lower_pos ⟨by omega,a.bound,by simp [e,t]⟩
      e (by omega) (by omega) v (paid_zero o) c b⟩
  | before _ h ih =>
    obtain ⟨k,d,v,u⟩ := a.mid
    obtain ⟨g,c⟩ := ih d
    have f := d.le
    have f' := u.lt h
    obtain ⟨t,b⟩ := (h.read T).1 (by omega) u (by rw [u.flip T v,g]; rfl)
    exact ⟨t,write_middle_pos ⟨by omega,a.bound,by simp [e,t]⟩
      e (paid_zero o) (by omega) f' v c b⟩

theorem Opened.read (T : Turns o) (e : o.pos 0 = true) (h : Opened (contour o)) :
    Free o 0 o.size 0 := by
  obtain ⟨A,B,u,b,h⟩ := h
  have all := arc_all o
  rw [h] at all
  obtain ⟨v,r⟩ := all.head
  obtain ⟨v',r'⟩ := r.head
  obtain ⟨z,d,q,k⟩ := r'.mid
  obtain ⟨p,c⟩ := u.read T v' d
  have f := d.le
  have t : o.pos (z+1) = false := by rw [k.flip T q,p]; rfl
  have mx : z+1 ≤ o.size := Nat.le_trans k.le k.bound
  have a1 := write_leaf ⟨Nat.zero_lt_one,by omega,by simp [T.neg,e]⟩ v (.inr rfl) (paid_zero o)
  have a2 := write_lower_pos ⟨by omega,mx,by simp [e,t]⟩ e Nat.zero_lt_one
    (by omega) q (paid_zero o) a1 (c _ (paid_zero o))
  exact (b.read T e (by omega) ⟨t,a2⟩ k).2

end Morgan.DiskWords
