import PrefixBranch
import LeafSector
import SealedShortcut
import TerminalBranch

/-! Cutting out a segment between internal leaves keeps the two ends
coupled. The proof does not require closure of the segment under descent. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x : Nat}

/-- The charge of the terminal family changes at the first and last
straight steps only. Positive children may occur in addition. -/
structure EndFamily (r : Road) (p : Nat) : Prop where
  bound : p<r.len
  step : r.straight p
  shape : (p=0 ∧ r.Paired 0 (r.len-1)) ∨
    (p=r.len-1 ∧ r.Paired (r.len-1) 0) ∨
    (r.dir p=false ∧ r.Port p 0 ∧ r.Port p (r.len-1) ∧
      ∀ k, k<r.len → r.Port p k → k=0 ∨ k=r.len-1)

theorem Core.endFamily (c : r.Core) : ∃ p, r.EndFamily p := by
  have := c.long
  rcases c.ends_pair with e|e|⟨p,l,h,q⟩
  · exact ⟨0,c.ends.1,c.first,.inl ⟨rfl,e⟩⟩
  · exact ⟨r.len-1,by omega,c.ends.2,.inr (.inl ⟨rfl,e⟩)⟩
  exact ⟨p,l,h,.inr (.inr q)⟩

theorem EndFamily.location (f : r.EndFamily p) (c : r.Core)
    (s : r.Tip i) (t : r.Tip j) (l : 0<i) (v : j+1<r.len) :
    p<i ∨ j<p := by
  rcases f.shape with ⟨e,_⟩|⟨e,_⟩|⟨e,z,_⟩
  · omega
  · omega
  by_cases a : p=i
  · subst p;exact (s.none _ c.ends.1 z.1.1).elim
  by_cases b : p=j
  · subst p;exact (t.none _ c.ends.1 z.1.1).elim
  apply Classical.byContradiction
  intro h
  have := (c.inner_child s t (by omega) (by omega) f.step e c.ends.1 z.1).2.1
  omega

theorem EndFamily.ports (f : r.EndFamily p) (u : k<r.len) (d : r.Port p k) :
    k=0 ∨ k=r.len-1 := by
  rcases f.shape with ⟨rfl,h⟩|⟨h,e⟩|⟨_,_,_,q⟩
  · exact .inr (h.2.2 k u d)
  · rw [h] at d
    exact .inl (e.2.2 k u d)
  exact q k u d

theorem EndFamily.outside (f : r.EndFamily p) (c : r.Core)
    (s : r.Tip i) (t : r.Tip j) (l : 0<i) (v : j+1<r.len)
    (u : k<r.len) (d : r.Direct p k) : k<i ∨ j<k := by
  have w := f.location c s t l v
  cases y : r.dir k
  · have := f.ports u ⟨d,y⟩
    omega
  have a : k≠i := by
    rintro rfl
    exact Bool.noConfusion (y.symm.trans (s.ground c.active).1)
  have b : k≠j := by
    rintro rfl
    exact Bool.noConfusion (y.symm.trans (t.ground c.active).1)
  apply Classical.byContradiction
  intro h
  have := (c.inner_positive s t (by omega) (by omega) y f.bound f.step d).2
  omega

theorem EndFamily.crosses (f : r.EndFamily p) (c : r.Core) (l : 0<x) (v : x<r.len)
    (b : r.BalancedAt x p) (q : ∀ i, i<r.len → r.Direct p i → r.BalancedAt x i) :
    False := by
  have v0 := c.long
  have h := c.good.prefix_ports f.bound f.step c.active (Nat.le_of_lt v) q
  have g := (c.active p f.bound f.step).2
  unfold BalancedAt at b
  by_cases e : p=0
  · subst p
    have z := h (fun _ => 0) (by
      intro k u d y
      have := f.ports u d
      have := d.1.1.diff
      omega) (fun _ _ _ => rfl)
    rw [total_nil (f:=fun _ => 0) (n:=r.len) (fun _ _ => rfl),b,if_pos l,g] at z
    have t : r.dir 0=true := by
      rcases f.shape with ⟨_,t,_⟩|⟨r,_⟩|⟨_,d,_⟩
      · exact t
      · omega
      exact (d.1.1.diff rfl).elim
    rw [if_pos t] at z
    exact nonzero_weight r 0 (by omega)
  have m : r.Port p 0 ∧ (p=r.len-1 ∨ r.dir p=false) := by
    rcases f.shape with ⟨h,_⟩|⟨h,t⟩|⟨h,t,_⟩
    · contradiction
    · exact ⟨h.symm ▸ t.2.1,.inl h⟩
    exact ⟨t,.inr h⟩
  have z := h (fun k => if k=0 then r.weight 0 else 0) (by
    intro k u d y
    have := f.ports u d
    have hk : k=0 := by omega
    subst k
    rfl) (by
    intro k u a
    exact if_neg (by rintro rfl; exact a ⟨m.1,l⟩))
  rw [total_one (f:=fun k => if k=0 then r.weight 0 else 0) c.ends.1 (fun i _ u => if_neg u),if_pos rfl,b,g] at z
  apply nonzero_weight r 0
  rcases m.2 with w|w
  · simpa only [if_neg (show ¬p<x by omega)] using z.symm
  simp [w] at z
  exact z.symm

#print axioms EndFamily.crosses

theorem Clip.balance_outside (d : r.Clip i (j+1))
    (a : r.Active) (b : (r.clipped i (j+1)).Active)
    (v : n≤(r.clipped i (j+1)).len) (h : (r.clipped i (j+1)).ClearCut n)
    (l : k<r.len) (g : r.straight k) (w : k<i ∨ j<k) :
    r.BalancedAt (takeIndex i (j+1) n) k := by
  obtain ⟨m,t,f,rfl⟩ := d.old_step l w
  have s := (d.same_straight t f).mpr g
  rw [BalancedAt,← d.same_prefix a b t f s v,← d.same_total a b t f s]
  by_cases o : m<n
  · rw [if_pos (d.strict o),h.left m o s]
  have q : ¬takeIndex i (j+1) m < takeIndex i (j+1) n := by
    by_cases z : m=n
    · subst m;omega
    have := d.strict (by omega : n<m)
    omega
  rw [if_neg q,h.right m (by omega) t s]

/-- For two internal leaves, a valid shortcut preserves the entire
terminal family. No cut can become clear. -/
theorem Clip.tip_core (d : r.Clip i (j+1)) (c : r.Core) (l : 0<i) (v : j+1<r.len)
    (s : r.Tip i) (t : r.Tip j)
    (w : turn (r.letters i (j+1-i))=riseOf (r.read i (j+1))) :
    (r.clipped i (j+1)).Core := by
  have b := d.active_grade (d.level_grade w) s.pulse t.pulse c.good c.active
  have u : i+1 < (r.clipped i (j+1)).len := by simp only [clipped];omega
  have z : takeIndex i (j+1) 0=0 := if_pos (Nat.zero_le _)
  have e := d.last_index
  refine ⟨d.good c.good,b,?_,⟨by omega,?_⟩,by omega,?_⟩
  · rw [d.same_straight (by omega) (by omega),z]
    exact c.first
  · let m := (r.clipped i (j+1)).len - 1
    have a : m < (r.clipped i (j+1)).len := by unfold m;omega
    have f : m ≠ i := by unfold m;omega
    have y := (d.plain a f).1
    rw [show m+1=(r.clipped i (j+1)).len by unfold m;omega,e] at y
    rw [d.same_straight a f,show takeIndex i (j+1) m=r.len-1 by omega]
    exact c.ends.2
  intro k g o _ h
  have m : 0 < takeIndex i (j+1) k := by have := d.strict g;omega
  have n : takeIndex i (j+1) k < r.len := by have := d.strict o;omega
  obtain ⟨p,f⟩ := c.endFamily
  apply f.crosses c m n (d.balance_outside c.active b (Nat.le_of_lt o) h
    f.bound f.step (f.location c s t l v))
  intro q l1 a
  exact d.balance_outside c.active b (Nat.le_of_lt o) h l1
    (c.good.child f.bound l1 f.step a.1.2) (f.outside c s t l v l1 a)

theorem Clip.tip_turn (d : r.Clip i (j+1)) (c : r.Core) (s : r.Tip i) (t : r.Tip j) :
    turn (r.letters i (j+1-i))=riseOf (r.read i (j+1)) := by
  obtain ⟨a,b⟩ := s.ground c.active
  obtain ⟨q,h⟩ := t.ground c.active
  have z : r.read i (j+1)<2 := (is_mark r i _).mpr (a.trans (q.symm.trans t.pulse))
  exact (d.dual_terminal s.pulse t.pulse (b.trans h.symm)).trans (mark_zero z).symm

#print axioms Clip.tip_core
end Morgan.Bank.Road
