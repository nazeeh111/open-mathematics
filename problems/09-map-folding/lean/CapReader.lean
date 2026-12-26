import ReadArc
import PushRules

/-! Both readings of a bounded cap are present in every closed chart. -/
namespace Morgan.DiskWords
open Disk Sweep Packed

variable {o : Outline} {i j b : Nat} {w : Word} {s : Int}

theorem Arc.cost (a : Arc o i j w) (c : Cap w s) : Budgeted o s := by
  have := a.length; have := a.bound
  obtain ⟨_,_,_⟩ := c.bounds
  unfold Budgeted
  omega

theorem Arc.revcost (a : Arc o i j w.reverse) (c : Cap w s) : Budgeted o s := by
  have l := a.length; rw [List.length_reverse] at l; have := a.bound
  obtain ⟨_,_,_⟩ := c.bounds
  unfold Budgeted
  omega

theorem Arc.quiet (a : Arc o (i+1) j w) (T : Turns o) (v : o.atom i = b) (m : b < 2) :
    o.pos (i+1) = o.pos i :=
  (Sweep.quiet T (Nat.le_trans a.le a.bound) (v ▸ m)).2

theorem Arc.flip (a : Arc o (i+1) j w) (T : Turns o) (v : o.atom i = 3) :
    o.pos (i+1) = !o.pos i := (reflex T (Nat.le_trans a.le a.bound) v).2

theorem neg_budget (h : Budgeted o s) : Budgeted o (-s) := by unfold Budgeted at *; omega

def Along (o : Outline) (w : Word) (s : Int) (p : Bool) :=
  ∀ {i j}, 2 ≤ i → Arc o i j w → o.pos i = p →
    o.pos j = !p ∧ Free o i j s

theorem leaf_read (T : Turns o) (p : Bool) : Along o [2] 0 p := by
  intro i j _ a e
  obtain ⟨h,a1⟩ := a.head
  cases a1 with
  | nil mx =>
    have q : o.pos (i+1) = !p := by rw [T.turn mx,h,e]; rfl
    exact ⟨q,write_leaf (a.span (by simp [q,e])) h (.inr rfl) (paid_zero o)⟩

theorem pass_read (T : Turns o) {p : Bool} (m : b < 2) (r : Along o w 0 p) :
    Along o (b::(w++[b])) 0 p := by
  intro i j l a e
  obtain ⟨v,c⟩ := a.head
  obtain ⟨z,rfl,d,h⟩ := c.last
  obtain ⟨g,u⟩ := r (by omega) d ((c.quiet T v m).trans e)
  have q := (Sweep.quiet T a.bound (show o.atom z < 2 by omega)).2.trans g
  exact ⟨q,write_pass (a.span (by simp [q,e])) (by omega) (by omega) u⟩

theorem Cap.read (T : Turns o) (h : Cap w s) :
    Along o w s true ∧ Along o w.reverse s false := by
  induction h with
  | leaf => exact ⟨leaf_read T true,leaf_read T false⟩
  | @skip x s b h m ih =>
    constructor
    · intro i j l a e
      obtain ⟨z,rfl,d,v⟩ := a.last
      obtain ⟨g,u⟩ := ih.1 l d e
      have q := (Sweep.quiet T a.bound (show o.atom z < 2 by omega)).2.trans g
      have k := a.cost (.skip h m)
      rw [← v] at k ⊢
      exact ⟨q,write_skip_pos (a.span (by simp [q,e])) e (by omega) k (d.cost h) (by omega) u⟩
    · intro i j l a e
      have k := a.revcost (.skip h m)
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append] at a
      obtain ⟨v,d⟩ := a.head
      obtain ⟨g,u⟩ := ih.2 (by omega) d ((d.quiet T v m).trans e)
      rw [← v] at k ⊢
      exact ⟨g,write_skip_neg (a.span (by simp [g,e])) e (by omega) k (d.revcost h) (by omega) u⟩
  | pass _ m ih =>
    simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,List.cons_append]
    exact ⟨pass_read T m ih.1,pass_read T m ih.2⟩
  | @split x y s a b ih jh =>
    constructor
    · intro i j l d e
      obtain ⟨z,u,v,r⟩ := d.mid
      obtain ⟨g,c⟩ := ih.1 l u e
      have f := u.lt a
      obtain ⟨k,h⟩ := jh.1 (by omega) r (by rw [r.flip T v,g]; rfl)
      exact ⟨k,write_middle_pos (d.span (by simp [e,k])) e (u.cost a) f (r.lt b) v c h⟩
    · simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
      intro i j l d e
      obtain ⟨z,u,v,r⟩ := d.mid
      obtain ⟨g,c⟩ := jh.2 l u e
      have f := u.revlt b
      obtain ⟨k,h⟩ := ih.2 (by omega) r (by rw [r.flip T v,g]; rfl)
      exact ⟨k,write_middle_neg (d.span (by simp [e,k])) e (r.revcost a) (r.revcost a)
        f (r.revlt a) v (.inr rfl) c h⟩
  | @raise x y s a b ih jh =>
    constructor
    · intro i j l d e
      obtain ⟨v,r⟩ := d.head
      obtain ⟨z,u,h⟩ := r.split
      obtain ⟨g,c⟩ := ih.2 (by omega) u (by rw [r.flip T v,e]; rfl)
      have f := u.revlt a
      obtain ⟨k,w⟩ := jh.1 (by omega) h g
      exact ⟨k,write_upper_pos (d.span (by simp [e,k])) e (u.revcost a) (by omega) (h.lt b) v c w⟩
    · simp only [List.reverse_cons,List.reverse_append,List.reverse_reverse]
      intro i j l d e
      obtain ⟨j,rfl,r,v⟩ := d.last
      obtain ⟨z,u,h⟩ := r.split
      obtain ⟨g,c⟩ := jh.2 l u e
      have f := u.revlt b
      obtain ⟨k,w⟩ := ih.1 (by omega) h g
      have q : o.pos (j+1) = true := by rw [(reflex T d.bound v).2,k]; rfl
      have rj := h.lt a
      exact ⟨q,write_upper_neg (d.span (by simp [e,q])) e (u.revcost b)
        f (by omega) v (paid_zero o) (.inr rfl) c (by simpa using w)⟩
  | @lower x y s a b ih jh =>
    constructor
    · intro i j l d e
      obtain ⟨j,rfl,r,v⟩ := d.last
      obtain ⟨z,u,h⟩ := r.split
      obtain ⟨g,c⟩ := ih.1 l u e
      have f := u.lt a
      obtain ⟨k,w⟩ := jh.2 (by omega) h g
      have q : o.pos (j+1) = false := by rw [(reflex T d.bound v).2,k]; rfl
      have rj := h.revlt b
      exact ⟨q,write_lower_pos (d.span (by simp [e,q])) e f (by omega) v (u.cost a) c w⟩
    · simp only [List.reverse_append,List.reverse_reverse,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append]
      intro i j l d e
      obtain ⟨v,r⟩ := d.head
      obtain ⟨z,u,h⟩ := r.split
      obtain ⟨g,c⟩ := jh.1 (by omega) u (by rw [r.flip T v,e]; rfl)
      have f := u.lt b
      obtain ⟨k,w⟩ := ih.2 (by omega) h g
      exact ⟨k,write_lower_neg (d.span (by simp [e,k])) e (by omega) (h.revlt a) v
        (h.revcost a) (by omega) c w⟩

end Morgan.DiskWords
