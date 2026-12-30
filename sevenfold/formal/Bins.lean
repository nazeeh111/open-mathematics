import Scales
import Contract

namespace Nets

def mesh (m R : Nat) := (R-1) / (8*m) + 1
def slots (m : Nat) := 2*m*(8*m)+1
def loc (m R : Nat) (u : Int) (i : Nat) := u+↑(i * mesh m R)
def bin (m R : Nat) (u : Int) (i : Nat) (x : Int) : Prop :=
  loc m R u i ≤ x ∧ x < loc m R u i + mesh m R

variable {m R i j : Nat} {u x y : Int} {w : Word}

theorem inBin (pos : 0<m) (left : u ≤ x) (right : x ≤ u+↑((2*m)*R)) :
    ∃ i, i < slots m ∧ bin m R u i x := by
  let a := (x-u).toNat
  let k := mesh m R
  have kpos : k>0 := Nat.succ_pos _
  have small : R ≤ (8*m)*k := by
    have big : 0 < 8*m := by omega
    have h := Nat.mod_lt (R-1) big
    have e := Nat.div_add_mod (R-1) (8*m)
    unfold k mesh
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have mul := Nat.mul_le_mul_left (2*m) small
  have ae : x-u=a := by unfold a; omega
  have bound : a < slots m * k := by
    unfold slots
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  refine ⟨a/k, (Nat.div_lt_iff_lt_mul kpos).mpr bound,?_⟩
  have e := Nat.div_add_mod a k
  rw [Nat.mul_comm k] at e
  have h := Nat.mod_lt a kpos
  change u+↑(a/k*k) ≤ x ∧ x < u+↑(a/k*k)+k
  omega

theorem meshBound {l : Nat} (pos : 0<R) (h : R ≤ 2*m*l) :
    4*(mesh m R - 1) < l := by
  have e := Nat.div_mul_le_self (R-1) (8*m)
  have p : mesh m R-1=(R-1)/(8*m) := by simp [mesh]
  rw [p]
  apply Nat.lt_of_mul_lt_mul_left (a:=2*m)
  rw [← Nat.mul_assoc,show 2*m*4 = 8*m by omega, Nat.mul_comm (8*m)]
  omega

structure Limb where
  x : Int
  len : Nat
  inside : Plan
  deriving Repr

def Limb.child (e : Limb) : Placement := ⟨e.x+e.len,e.inside⟩
def Limb.gap (e : Limb) := e.len + e.inside.width + e.len

structure Selected (m : Nat) (t : Placement) (e : Limb) : Prop where
  pick : ∃ q r, Pick t.s t.p q e.x e.len e.inside r
  long : t.p.width ≤ 2*m*e.len

variable {t : Placement} {e : Limb} {P : Placement → Prop}

theorem select_one (hm : 0<m) (n : t.p.size ≤ m) (pos : 0<t.p.width) :
    ∃ e, Selected m t e := by
  obtain ⟨q,x,l,b,r,hit,long⟩ := chooseLeg hm n pos t.s
  exact ⟨⟨x,l,b⟩,⟨q,r,hit⟩,long⟩

theorem Selected.bins (hm : 0<m) (s : Selected m t e) (h : Scale m R u P) (p : P t) :
    (∃ i, i < slots m ∧ bin m R u i e.child.s) ∧
    (∃ j, j < slots m ∧ bin m R u j e.child.seg.b) := by
  have a := h.left t p
  have b := h.right t p
  obtain ⟨q,r,hit⟩ := s.pick
  have f := hit.sizes.left
  have g := hit.sizes.right
  simp only [Limb.child,Placement.seg]
  exact ⟨inBin hm (by omega) (by omega),inBin hm (by omega) (by omega)⟩

theorem Selected.smallWindow (s : Selected m t e) (pos : 0<R) (lo : R ≤ t.p.width)
    (l : bin m R u i e.child.s) (r : bin m R u j e.child.seg.b) (v : Fits w t.s t.p) :
    Guard w (loc m R u i) (loc m R u j) (↑(mesh m R)-1) e.child.seg := by
  obtain ⟨q,t',hit⟩ := s.pick
  obtain ⟨g,_⟩ := hit.parts v
  have d := meshBound pos (Nat.le_trans lo s.long)
  have p : mesh m R > 0 := Nat.succ_pos _
  simp only [Limb.child,Placement.seg,bin] at l r ⊢
  refine ⟨l.1,by dsimp; omega,by dsimp; omega,by dsimp; omega,r.1,g.child,?_⟩
  intro k ka kb
  have bk : k < e.len := by omega
  have z := g.cancel (↑e.len-k) (by omega) (by omega)
  rwa [show e.x+(↑e.len-k)=e.x+e.len-k by omega,
       show e.x+e.len+e.inside.width+e.len-(↑e.len-k)=e.x+e.len+e.inside.width+k by omega] at z

theorem firstFailure {e f : Limb} (he : Leg w e.x e.len e.inside)
    (hf : Leg w f.x f.len f.inside) (eq : e.child=f.child) : e=f := by
  have a : e.x+e.len=f.x+f.len := congrArg Placement.s eq
  have b : e.inside=f.inside := congrArg Placement.p eq
  have u := he.len
  have v := hf.len
  rcases Nat.lt_trichotomy e.len f.len with h|h|h
  · have g := hf.cancel (↑f.len-e.len) (by omega) (by omega)
    rw [show f.x+(↑f.len-e.len)=e.x by omega,
        show f.x+f.len+f.inside.width+f.len-(↑f.len-e.len)=e.x+e.len+e.inside.width+e.len by rw [b]; omega] at g
    exact (he.parent g).elim
  · have c : e.x=f.x := by omega
    cases e; cases f; simp_all
  · have g := he.cancel (↑e.len-f.len) (by omega) (by omega)
    rw [show e.x+(↑e.len-f.len)=f.x by omega,
        show e.x+e.len+e.inside.width+e.len-(↑e.len-f.len)=f.x+f.len+f.inside.width+f.len by rw [b]; omega] at g
    exact (hf.parent g).elim

end Nets
