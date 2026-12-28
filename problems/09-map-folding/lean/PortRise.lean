import SinglePort

namespace Morgan.Bank.Road
open Sweep

variable {r : Road} {i j k : Nat}

theorem Active.enter (a : r.Active) (l : i<r.len) (p : r.straight i) :
    r.level i = r.base i - 2*r.wind i i := by
  rw [wind,crossing,if_neg (Nat.lt_irrefl _)]
  exact (a _ l p).1

theorem Active.leave (a : r.Active) (l : i<r.len) (p : r.straight i) :
    r.level i = 2-r.base i - 2*r.wind (i+1) i := by
  have b := (weight_balance r i).mpr (a _ l p).2
  rw [wind,crossing,if_pos (Nat.lt_succ_self _),total_step,signal_off (no_self _ _),
    Int.add_zero,Int.mul_sub,(a _ l p).1]
  omega

theorem Single.agree (d : r.Single i j) (c : r.Core) (u : k<r.len) (n : k≠j) :
    r.signal i k=r.signal j k := by
  by_cases h : r.transit i k
  · rw [signal_on h,signal_on (d.branch c.good u h n)]
  rw [signal_off h,signal_off (show ¬r.transit j k from fun t => h (d.goes.trans t))]

theorem Single.incoming (d : r.Single i j) (c : r.Core)
    (x : k≤i) (y : k≤j) : r.wind k i = r.wind k j := by
  have z : total (r.signal i) k=total (r.signal j) k :=
    total_same (fun n u => d.agree c (by have := d.left;omega) (by omega))
  rw [wind,wind,crossing,crossing,if_neg (Nat.not_lt_of_le x),if_neg (Nat.not_lt_of_le y),
    z,d.colors c]

theorem Single.rise (d : r.Single i j) (c : r.Core) :
    (i<j → r.level j=r.level i+1) ∧ (j<i → r.level i=r.level j+1) := by
  have f := c.good.child d.left d.right d.pulse d.goes.2
  have x : r.base i=0 := by simp [base,d.pair.1]
  have y : r.base j=1 := by simp [base,d.pair.2.1.2]
  constructor
  · intro b
    rw [c.active.leave d.right f,c.active.enter d.left d.pulse,← (d.roof c).1 j d.right f,
      d.incoming c (Nat.le_refl _) (Nat.le_of_lt b),y,x]
    omega
  intro b
  rw [c.active.leave d.left d.pulse,c.active.enter d.right f,(d.roof c).2 i d.left d.pulse,
    d.incoming c (Nat.le_of_lt b) (Nat.le_refl _),y,x]
  omega

def Simple (r : Road) (i j : Nat) := r.Single i j ∨ r.Single j i

theorem Simple.links (d : r.Simple i j) (c : r.Core) (l : k<r.len)
    (p : k%2=i%2) (x : k≠i) (y : k≠j) :
    r.clears i (j+1) k ∧ r.clears j (i+1) k := by
  rcases d with d|d
  · exact d.links c l p x y
  exact (d.links c l (p.trans d.goes.1.symm) y x).symm

theorem Simple.nested (d : r.Simple i j) (c : r.Core) (f : i<j) : r.Nesting i j := by
  have g := c.good
  have a := c.active
  have l := d.elim (fun t => t.left) (fun t => t.right)
  have u := d.elim (fun t => t.right) (fun t => t.left)
  have p := d.elim (fun t => t.goes.1) (fun t => t.goes.1.symm)
  have z := g.onSame (Nat.le_of_lt l) (Nat.le_of_lt u) p
  obtain ⟨s,t⟩ := d.elim (fun v => v.hooks g a) (fun v => (v.hooks g a).symm)
  have m : r.straight i ∧ r.read i (i+1)=r.read j (j+1) := by
    rcases d with d|d
    · exact ⟨d.pulse,d.same g a⟩
    exact ⟨g.child u l d.pulse d.goes.2,(d.same g a).symm⟩
  refine ⟨⟨by omega,u,by omega,by rw [g.flip u,z],s.to_out,?_⟩,
    ⟨by omega,u,p,by rw [g.flip l,z],t.to_out,?_⟩,m.1,m.2,s.mark,t.mark⟩
  · intro k h e v
    exact (d.links c h e (by omega) (by omega)).1
  intro k x y e
  exact (d.links c (by omega) e (by omega) (by omega)).2

theorem Simple.used (d : r.Simple i j) (l : i<j) (c : r.Core)
    (s : ActiveBefore r.len) : r.Paper := by
  have w := d.nested c l
  have m : r.level j=r.level i+1 :=
    d.elim (fun b => (b.rise c).1 l) (fun b => (b.rise c).2 l)
  have e := height_bridge w.loop.dist w.pulse
  have y := (is_pulse r j).mp (w.equal ▸ (is_pulse r i).mpr w.pulse)
  exact w.clip.used (w.contract c.good (by omega) s.shorter) w.pulse y c.good c.active s

theorem Single.used (d : r.Single i j) (c : r.Core) (s : ActiveBefore r.len) :
    r.Paper := by
  rcases Nat.lt_or_gt_of_ne d.goes.diff with f|f
  · exact Simple.used (.inl d) f c s
  exact Simple.used (.inr d) f c s

#print axioms Single.used
end Morgan.Bank.Road
