import TwoCuts

/-! An exact test for pairing the ends of a window with two equalities of cut vectors. It applies also when the boundary vector recurs in the interior. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


theorem Good.mixed_effects (g : r.Good) (o : r.len%2=1)
    (nest : (r.dir 0=true ∧ r.contains 0 r.len) ∨
       (r.dir r.len=true ∧ r.contains r.len 0)) :
    flow (r.dir 0) r.word = r.probes true + r.probes false ∧
    turn r.word = 1 + r.probes true - r.probes false := by
  have b : r.closing false = -1 ∧ r.closing true = 1 := by
    rcases nest with ⟨p,h⟩|⟨p,h⟩
    · have a := within_wall h false
      have b := within_wall h true
      have s : r.chart.side 0 = (if r.wall 0 true < r.wall 0 false then (1:Int) else -1) := by
        change (if r.dir 0=r.face 0 then (1:Int) else -1)=_
        simp [face,p]
      unfold lo hi at a b
      rw [closing,closing,s]
      (repeat' split) <;> constructor <;> omega
    have a := within_wall h false
    have b := within_wall h true
    have s : r.chart.side r.len =
        (if r.wall r.len true < r.wall r.len false then (1:Int) else -1) := by
      change (if r.dir r.len=r.face r.len then (1:Int) else -1)=_
      simp [face,p]
    have e : r.chart.side r.len = -r.chart.side 0 := by
      rw [g.legal.color (show r.len<r.chart.s.n from Nat.lt_succ_self _),
        if_neg (by omega)]
    rw [e] at s
    unfold lo hi at a b
    rw [closing,closing]
    split at s <;> (repeat' split) <;> constructor <;> omega
  obtain ⟨x,y⟩ := g.both_rows o
  omega

/-- For opposite directions the two signed endpoint sums
are the only numerical tests still needed. -/
theorem TwoCuts.usable_iff (w : r.TwoCuts i j) (c : r.Core)
    (v : r.dir i ≠ r.dir j) :
    r.UsableEnds i j ↔ (r.sectionAt i (j+1)).probes true = 0 ∧
                       (r.sectionAt i (j+1)).probes false = 0 := by
  have l := w.lt
  have b := w.bound
  have g := c.good.sectionAt (show i≤r.len by omega) (show j+1≤r.len by omega)
  obtain ⟨p,s,z⟩ := w.mixed c v
  have o : (r.sectionAt i (j+1)).len%2=1 := by rw [section_size]; omega
  have e : (r.dir (i+0)=true ∧ r.contains (i+0) (i+(j+1-i))) ∨
      (r.dir (i+(j+1-i))=true ∧ r.contains (i+(j+1-i)) (i+0)) := by
    rw [Nat.add_zero,Nat.add_sub_of_le (by omega : i≤j+1)]
    rw [← (show r.dir j = r.dir (j+1) from w.last)]
    exact z
  have z' : (flow ((r.sectionAt i (j+1)).dir 0) (r.sectionAt i (j+1)).word = 0 ∧
      turn (r.sectionAt i (j+1)).word = 1) ↔
      ((r.sectionAt i (j+1)).probes true = 0 ∧ (r.sectionAt i (j+1)).probes false = 0) := by
    obtain ⟨a,b⟩ := g.mixed_effects o e
    constructor <;> intro h <;> omega
  rw [← z', section_rise r w.order w.last,
    section_flow r l w.first v s,UsableEnds]
  constructor
  · rintro (h|⟨_,a,b⟩)
    · exact False.elim (v (h.1.trans h.2.symm))
    exact ⟨b,by omega⟩
  rintro ⟨b,a⟩
  exact .inr ⟨s,by omega,b⟩

theorem Stuck.nonzero_probe (w : r.Stuck i j) (d : r.Residual)
    (f : r.PrimitiveWindow i j) :
    ∃ a, (r.sectionAt i (j+1)).probes a ≠ 0 := by
  obtain ⟨v,_⟩ := w.primitive_failure d f
  have n := w.no_peel d (f.interior_test d.toCore w.toRaised)
  rw [(f.twoCuts d.toCore).usable_iff d.toCore v] at n
  by_cases h : (r.sectionAt i (j+1)).probes true = 0
  · exact ⟨false,fun t => n ⟨h,t⟩⟩
  exact ⟨true,h⟩

#print axioms Good.mixed_effects
#print axioms TwoCuts.usable_iff
#print axioms Stuck.nonzero_probe
end Morgan.Bank.Road
