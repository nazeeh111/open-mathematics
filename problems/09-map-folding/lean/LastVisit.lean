import LateFan

/-! Between the entrance to the chosen side and the next contact all
straight steps are negative roots. In particular the entire cut
vector is constant, not only its projection. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y v m : Nat}

theorem flux_still (e : ¬r.inFan i j) :
    r.flux i (j+1)=r.flux i j := by
  rw [flux_step,spoke_off e,Int.add_zero]

def Idle (r : Road) (j : Nat) := r.dir j=false ∧
    ∀ m, m<r.len → r.straight m → ¬r.transit m j

theorem Idle.same (q : r.Idle j) (c : r.Core) : r.EqualWind j (j+1) := by
  intro k l p
  have t := (c.active _ l p).2
  rw [wind,wind,crossing,crossing,total_step,signal_off (q.2 k l p),Int.add_zero,t]
  by_cases e : k=j
  · subst k
    simp [q.1]
  have w : k<j+1 ↔ k<j := by omega
  simp only [w]

theorem Latest.idle (f : r.Latest i k) (c : r.Core) (l : j<r.len) (p : r.straight j)
    (h : r.flux i j≠0) (w : ¬r.inFan i j) : r.Idle j := by
  have v : r.flux i (j+1)≠0 := by rw [flux_still w];exact h
  have q : r.dir j=false := by
    cases u : r.dir j
    · rfl
    exact (f.from_one c l p u h v).elim
  refine ⟨q,?_⟩
  intro n a t u
  obtain ⟨m,y,b,d⟩ := c.good.parent a t u
  have z (x : Nat) (g : limb m x) : r.dir m=true ∧ r.flux i x≠0 := by
    obtain ⟨z,r1,r2⟩ := d.1.both g
    have z1 : r.Door m j x z := ⟨y,l,b,d,g,r1,r2⟩
    have a1 := f.toFan.door c z1
    rw [g.constant b,r1.constant p,q,if_pos rfl] at a1
    have z2 : r.flux i z≠0 := by rcases r1 with rfl|rfl <;> assumption
    cases l1 : r.dir m
    · rw [if_neg (by simp [l1])] at a1
      exact (z2 a1.symm).elim
    rw [if_pos l1] at a1
    exact ⟨rfl,by rw [a1];exact z2⟩
  exact f.from_one c y b (z _ (.inl rfl)).1 (z _ (.inl rfl)).2 (z _ (.inr rfl)).2

theorem Latest.plateau (f : r.Latest i k) (c : r.Core)
    (b : x≤y) (u : y≤r.len) (h : r.flux i x≠0)
    (a : ∀ m, x≤m → m<y → ¬r.inFan i m) : r.EqualWind x y := by
  induction y with
  | zero =>
    have z : x=0 := by omega
    subst x;exact fun _ _ _ => rfl
  | succ y ih =>
    by_cases l : x=y+1
    · subst x;exact fun _ _ _ => rfl
    have g : r.EqualWind x y := ih (by omega) (by omega) (fun m v e => a m v (by omega))
    apply g.trans
    by_cases p : r.straight y
    · have q : r.flux i y≠0 := by
        rw [← f.toFan.equal c (by omega) (by omega) g];exact h
      exact (f.idle c (by omega) p q (a y (by omega) (by omega))).same c
    exact c.good.across_turn u p

end Morgan.Bank.Road
