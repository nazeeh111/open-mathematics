import Relay
import Witness

namespace IntervalAvoidance.Relay
open StateAvoidance

variable (t s : Layout)

def start := s.B-(low t)%s.D
def mixed : List (Pair s t) :=
  Sum.inr (t.C 0) :: (List.range s.p).map (fun i => Sum.inl (s.O (start t s+i)))

theorem mixed_size : (mixed t s).length=s.p+1 := by simp [mixed]
theorem mixed_clean (act : s.active ((low t)%s.D)) : (mixed t s).Nodup := by
  unfold mixed
  apply List.nodup_cons.mpr
  refine ⟨by simp,?_⟩
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (show (List.range s.p).Nodup from List.nodup_range)
  intro i j hi hj ne e
  have a := List.mem_range.mp hi
  have b := List.mem_range.mp hj
  have u := s.size
  unfold Layout.active at act
  have r : start t s+s.p ≤ s.m := by unfold start; omega
  have z := injO s (by omega) (by omega) (Sum.inl.inj e)
  exact ne (by omega)

theorem at_left {i : Nat} (hi : i<s.m) (act : s.active ((low t)%s.D)) :
    Sum.inl (s.O i) ∈ mixed t s ↔ start t s ≤ i ∧ i < start t s+s.p := by
  have sm := s.size
  have lim : start t s+s.p ≤ s.m := by unfold start; unfold Layout.active at act; omega
  simp only [mixed,List.mem_cons,List.mem_map,List.mem_range]
  constructor
  · rintro (no|⟨j,hj,e⟩)
    · contradiction
    have a := injO s (by omega) (by omega) (Sum.inl.inj e)
    omega
  · rintro ⟨l,h⟩
    exact Or.inr ⟨i-start t s,by omega,by rw [Nat.add_sub_of_le l]⟩

theorem on_window (hs : s.L=1) {i : Nat} (hi : i<s.m)
    (act : s.active ((low t)%s.D)) :
    run (step t s) (Sum.inl (s.O i)) (suffix t) = Sum.inl (s.C 0) ↔
      start t s ≤ i ∧ i < start t s+s.p := by
  have P := patch0 t s hs
  change run _ (step t s (Sum.inl (s.O i)) a) (block (low t)) = _ ↔ _
  rw [P.fixed hi,P.channel.pushO _ _ hi]
  let x := low t%s.D+i
  have sz := s.size
  unfold Layout.active at act
  unfold start
  by_cases l : x<s.B
  · rw [s.read_left l]
    exact iff_of_false (fun e => s.O_ne _ (Nat.mod_lt _ sz.1) (Sum.inl.inj e))
      (by unfold x at *; omega)
  by_cases r : x<s.B+s.p
  · rw [s.read_gap (Nat.le_of_not_gt l) r]
    exact iff_of_true rfl (by unfold x at *; omega)
  rw [s.read_right (Nat.le_of_not_gt r) (by unfold x; omega)]
  exact iff_of_false (fun e => s.O_ne _ (Nat.mod_lt _ sz.1) (Sum.inl.inj e))
    (by unfold x at *; omega)

def last (u : Layout) (x : u.St) :=
  x=u.C 0 ∨ x=u.G 0 ∨ ∃ i < u.m, x=u.O i

theorem out (u : Layout) (hl : u.L=1) (x : u.St) : last u (u.step x a) := by
  rcases u.gate_image x with ⟨j,hj,e⟩|h
  · by_cases z : j=0
    · exact Or.inl (by rwa [z] at e)
    · rw [show j=u.L by omega,u.end_chain] at e
      exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr h)

theorem split_image (ht : t.L=1) (hs : s.L=1) {x : Pair s t} (r : R t s x) :
    (∃ y, last s y ∧ x=Sum.inl y) ∨ (∃ y, last t y ∧ x=Sum.inr y) := by
  obtain ⟨y,rfl⟩ := r
  cases y with
  | inl y =>
    simp only [step]
    split
    · exact Or.inr ⟨_,Or.inl rfl,rfl⟩
    · exact Or.inl ⟨_,out s hs y,rfl⟩
  | inr y =>
    simp only [step]
    split
    · exact Or.inl ⟨_,Or.inl rfl,rfl⟩
    · exact Or.inr ⟨_,out t ht y,rfl⟩

theorem mixed_correct (ht : t.L=1) (hs : s.L=1) (act : s.active ((low t)%s.D))
    (x : Pair s t) (r : R t s x) :
    x ∈ mixed t s ↔ run (step t s) x (suffix t) = Sum.inl (s.C 0) := by
  have F := patch0 t s hs
  have J := patch1 t s ht
  have fg : step t s (Sum.inl (s.C 0)) a = Sum.inl (s.G 0) := F.channel.advance 0
  have ng : Sum.inl (s.G 0) ∉ mixed t s := by
    simp only [mixed,List.mem_cons,List.mem_map,List.mem_range]
    rintro (e|⟨i,h,e⟩)
    · contradiction
    have sz := s.size
    have bound : start t s+s.p ≤ s.m := by unfold Layout.active at act; unfold start; omega
    exact diff s (by omega) s.period (Sum.inl.inj e)
  have nq : Sum.inl (s.C 0) ∉ mixed t s := by
    simp only [mixed,List.mem_cons,List.mem_map,List.mem_range]
    rintro (e|⟨i,h,e⟩)
    · contradiction
    have bound : start t s+s.p ≤ s.m := by unfold Layout.active at act; unfold start; omega
    exact s.O_ne _ (by omega) (Sum.inl.inj e)
  rcases split_image t s ht hs r with ⟨y,l,rfl⟩|⟨y,l,rfl⟩
  · rcases l with rfl|rfl|⟨i,hi,rfl⟩
    · apply iff_of_false nq
      change run _ (step t s (Sum.inl (s.C 0)) a) (block (low t)) ≠ _
      rw [fg,F.guard,if_pos act]
      split
      · exact fun e => by contradiction
      · exact fun e => s.O_ne _ s.size.1 (Sum.inl.inj e)
    · apply iff_of_false ng
      change run _ (step t s (Sum.inl (s.G 0)) a) (block (low t)) ≠ _
      rw [F.coreQ,F.channel.advance]
      exact fun e => neqG s s.period (Sum.inl.inj e).symm
    · exact (at_left t s hi act).trans (on_window t s hs hi act).symm
  · rcases l with rfl|rfl|⟨i,hi,rfl⟩
    · exact iff_of_true (by simp [mixed]) (enters t s ht)
    · have n : Sum.inr (t.G 0) ∉ mixed t s := by
        simp [mixed,Ne.symm (neqG t t.period)]
      apply iff_of_false n
      change run _ (step t s (Sum.inr (t.G 0)) a) (block (low t)) ≠ _
      rw [J.coreQ,J.channel.advance]
      exact fun e => by contradiction
    · have n : Sum.inr (t.O i) ∉ mixed t s := by simp [mixed,t.O_ne _ hi]
      apply iff_of_false n
      change run _ (step t s (Sum.inr (t.O i)) a) (block (low t)) ≠ _
      rw [J.fixed hi,J.channel.pushO _ _ hi]
      cases t.read (low t % t.D+i) <;> exact fun e => by contradiction

theorem fixed_suffix (ht : t.L=1) (hs : s.L=1) (act : s.active ((low t)%s.D))
    {vs : List Word} (d : Channel.Descent (step t s) (R t s) (mixed t s) vs) :
    ∃ v ∈ vs, (t.p-s.p)*t.fee ≤ v.length := by
  obtain ⟨v,h,b⟩ := barrier t s ht (mixed_correct t s ht hs act) d
  rw [mixed_size,Nat.add_sub_cancel] at b
  exact ⟨v,h,by rw [Nat.sub_mul]; omega⟩

end IntervalAvoidance.Relay

#print axioms IntervalAvoidance.Relay.mixed_clean
#print axioms IntervalAvoidance.Relay.mixed_correct
#print axioms IntervalAvoidance.Relay.fixed_suffix
