import BalancedStarts

namespace Morgan.Bank.Road
open Sweep

variable {r s : Road} {i j k : Nat} {c : Int}

theorem Aligned.relabel (a : r.Aligned c) (e : s.len=r.len)
    (w : ∀ k, k≤s.len → s.wall k=r.wall k) (d : ∀ k, k≤s.len → s.dir k=r.dir k) :
    s.Aligned c := by
  intro i l p
  have z := a i (by omega) (by unfold straight at p; rw [d i (by omega),d _ l] at p; exact p)
  have h : ∀ k, k≤s.len → s.shadow k=r.shadow k := by
    have t (k : Nat) (m : k ≤ s.len) : s.around 0 k=r.around 0 k := by
      simp only [around,lo,hi,d k m,w k m,w 0 (Nat.zero_le _)]
    intro k
    induction k with
    | zero => intro f; simp [shadow,total,t _ f]
    | succ k ih =>
      intro m
      rw [shadow,shadow,total_step,total_step,t _ m]
      exact congrArg (· + _) (ih (by omega))
  rw [h _ (by omega),z]

theorem around_clip (r : Road) (i j k : Nat) :
    (r.clipped i j).around 0 k = r.around 0 (takeIndex i j k) := by
  have z : takeIndex i j 0=0 := if_pos (Nat.zero_le _)
  simp only [around,lo,hi,clipped,z]

theorem shadow_next (r : Road) (k : Nat) : r.shadow (k+1) =
    r.shadow k + r.around 0 (k+1) := total_step _ _

theorem shadow_left (r : Road) (h : k≤i) :
    (r.clipped i j).shadow k = r.shadow k := by
  induction k with
  | zero => simp [shadow,total,around_clip,show takeIndex i j 0=0 from if_pos (Nat.zero_le _)]
  | succ k ih =>
    rw [shadow_next,shadow_next,around_clip,show takeIndex i j (k+1)=k+1 from if_pos h]
    have t := ih (by omega)
    exact congrArg (· + _) t

theorem paired_shadow (e : r.shadow i=r.shadow j) (h : i≤k) :
    (r.clipped i (j+1)).shadow k = r.shadow (j+(k-i)) := by
  induction k with
  | zero =>
    have t : i=0 := by omega
    subst i
    simpa using (shadow_left (j:=j+1) r (Nat.le_refl 0)).trans e
  | succ k ih =>
    by_cases m : i=k+1
    · subst i
      rw [shadow_left r (Nat.le_refl _),Nat.sub_self,Nat.add_zero j,e]
    have q := ih (by omega)
    have z : takeIndex i (j+1) (k+1) = j+(k-i)+1 := by
      rw [takeIndex,if_neg (by omega)]
      omega
    rw [show j+(k+1-i)=j+(k-i)+1 by omega,shadow_next,shadow_next,around_clip,z]
    exact congrArg (·+_) q

theorem Aligned.clip (a : r.Aligned c) (l : i<j) (u : j<r.len)
    (x : r.straight i) (y : r.straight j) : (r.clipped i (j+1)).Aligned c := by
  intro k m p
  change k < i+1+(r.len-(j+1)) at m
  change r.dir (takeIndex i (j+1) k)=r.dir (takeIndex i (j+1) (k+1)) at p
  by_cases t : k≤i
  · rw [shadow_left r t]
    by_cases f : k=i
    · subst k; exact a _ (by omega) x
    rw [takeIndex,if_pos t,takeIndex,if_pos (by omega)] at p
    exact a _ (by omega) p
  have h := a _ (by omega) x
  have w := a _ u y
  have q : r.shadow i=r.shadow j := by omega
  rw [paired_shadow q (by omega)]
  have z (k : Nat) (l : i<k) : takeIndex i (j+1) k=j+(k-i) := by
    rw [takeIndex,if_neg (by omega)];omega
  rw [z k (by omega),z (k+1) (by omega),show j+(k+1-i)=j+(k-i)+1 by omega] at p
  exact a (j+(k-i)) (by omega) p

end Morgan.Bank.Road
