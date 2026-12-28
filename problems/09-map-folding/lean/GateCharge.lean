import TerminalRoof

/-! Interior sums on either page, with the unmatched end terms removed. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

structure Gate (r : Road) : Prop extends Core r where
  plus : r.dir 0=true

theorem Gate.pair (c : r.Gate) : r.Coupled 0 (r.len-1) :=
  ⟨c.ends.1,by have := c.bound;omega,c.first,c.positive_start c.plus⟩

theorem Gate.door (c : r.Gate) : r.Door 0 (r.len-1) 0 r.len := by
  have t := c.pair
  have h := (t.reverse c.good c.active).1
  rw [Nat.sub_add_cancel c.ends.1] at h
  exact ⟨t.left,t.right,t.pulse,t.pair.2.1.1,.inl rfl,.inr (Nat.sub_add_cancel c.ends.1).symm,h⟩

def insideSum (f : Nat → Int) (n : Nat) := total f n-f 0

theorem inside_same {f g : Nat → Int} (l : 0<n) (w : ∀ i, 0<i → i<n → f i=g i) :
    insideSum f n=insideSum g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n; simp [insideSum,total]
    have z := ih (by omega) (fun i m b => w i m (by omega))
    unfold insideSum at *
    rw [total_step,total_step,w _ (by omega) (by omega)]
    omega

theorem inside_nil {f : Nat → Int} (l : 0<n) (w : ∀ i, 0<i → i<n → f i=0) :
    insideSum f n=0 := by
  rw [inside_same (g:=fun _ => 0) l w]
  simp only [insideSum,total_nil (f:=fun _ => 0) (fun _ _ => rfl),Int.sub_zero]

theorem inside_pair {f g : Nat → Int} (h : n%2=1)
    (step : ∀ k, k<n → k%2=i%2 → f k + f (k+1)=g k)
    (off : ∀ k, k<n → k%2≠i%2 → g k=0)
    (ends : i%2=0 → f 0 + f n = 0) :
    insideSum f n=total g n := by
  by_cases y : i%2=0
  · let F := fun j => if j<n then g j else 0
    have s : total f (n+1)=total F (n+1)+(if (n+1)%2=0 then 0 else f 0-F 0) := by
      apply balance_tip
      intro j b p
      rw [step j (by omega) (by omega)]
      have q : F j=g j := if_pos (by omega)
      have w : F (j+1)=0 := by
        unfold F
        split
        · exact off _ (by omega) (by omega)
        rfl
      rw [q,w,Int.add_zero]
    rw [total_step,total_step,if_pos (by omega),total_same (f:=F) (g:=g) (fun _ b => if_pos b),
      show F n=0 from if_neg (Nat.lt_irrefl n)] at s
    have := ends y
    unfold insideSum
    omega
  have s : total f n=total g n+(if n%2=0 then 0 else f 0-g 0) := by
    apply balance_tip
    intro j l d
    rw [step j (by omega) (by omega),off (j+1) l (by omega),Int.add_zero]
  rw [if_neg (by omega),off 0 (by omega) (by omega)] at s
  unfold insideSum
  omega

theorem Good.side_drop (g : r.Good) (l : i<r.len) :
    r.chart.side (i+1) = -r.chart.side i := g.legal.reverse i (Nat.succ_lt_succ l)

theorem Core.side_end (c : r.Core) : r.chart.side r.len = -r.chart.side 0 := by
  rw [c.good.legal.color (show r.len<r.chart.s.n from Nat.lt_succ_self _),
    if_neg (by have := c.odd;omega)]

end Morgan.Bank.Road
