import Connectivity

/- On the same table and the same projected image, a different choice
   of final word has an exact one-point descent to the empty test. -/
namespace IntervalAvoidance.Relay
open StateAvoidance

variable (t s : Layout)
def thinList (j : Nat) : List (Pair s t) :=
  (List.range (s.p-j)).map (fun h => Sum.inl (s.O (s.y+h)))

theorem next_image (x : Pair s t) (u : Nat) :
    R t s (run (step t s) x (block u)) := by
  refine ⟨run (step t s) x (clock u),?_⟩
  exact (app (step t s) x (clock u) [a]).symm

theorem no_cross (hs : s.L=1) (x : s.St) (h : last s x)
    (u : Nat) (lt : u < s.B) :
    run (step t s) (Sum.inl x) (block u) = Sum.inl (s.go x (block u)) := by
  have P := patch0 t s hs
  have := endpoints s
  rw [P.apply_gate]
  apply if_neg
  rcases h with rfl|rfl|⟨i,hi,rfl⟩
  · rw [s.chain_clock s.one]
    exact neqG s P.valid.2.1
  · rw [s.guard_clock s.period,Nat.zero_add,Nat.mod_eq_of_lt (by omega : u<s.D)]
    exact fun e => (Nat.ne_of_lt lt) (injG s (by omega) P.valid.2.1 e)
  · have := s.size
    rw [s.outer_clock (by omega)]
    exact diff s (Nat.mod_lt _ s.period) P.valid.2.1

theorem first_copy (hs : s.L=1) (j : Nat) (x : s.St) (h : last s x) :
    run (step t s) (Sum.inl x) (s.tail j) = Sum.inl (s.go x (s.tail j)) := by
  have := s.size
  have := s.mass
  have := s.hp
  induction j generalizing x with
  | zero => exact no_cross t s hs x h _ (by omega)
  | succ j ih =>
    rw [Layout.tail,app,no_cross t s hs x h _ (by omega),s.app]
    apply ih
    rw [s.gate]
    exact out s hs _

theorem second_copy (ht : t.L=1) (gap : s.B+1 < low t) (j : Nat) :
    Closed (step t s) (localSet t Sum.inr) (s.tail j) := by
  have := s.size
  have := s.hp
  have r (i : Nat) (lt : i≤s.B) :
      Closed (step t s) (localSet t Sum.inr) (block i) :=
    (patch1 t s ht).remains i (by have := Nat.mod_le i t.D; omega)
  induction j with
  | zero => exact r _ (by omega)
  | succ j ih => exact combine (r _ (by omega)) ih

theorem thin_correct (ht : t.L=1) (hs : s.L=1) (gap : s.B+1 < low t)
    (j : Nat) (x : Pair s t) (r : R t s x) :
    x ∈ thinList t s j ↔ run (step t s) x (s.tail j) = Sum.inl (s.C 0) := by
  have sz := s.size
  have m := s.mass
  have hy : s.y=s.m-3*s.p := rfl
  rcases split_image t s ht hs r with ⟨x,l,rfl⟩|⟨x,l,rfl⟩
  · rw [first_copy t s hs j x l]
    simp only [thinList,List.mem_map,List.mem_range,Sum.inl.injEq]
    rcases l with rfl|rfl|⟨i,hi,rfl⟩
    · apply iff_of_false _ ((s.suffix_description j).1 0 (by omega))
      rintro ⟨i,h,e⟩
      exact s.O_ne _ (by omega) e
    · have no := (s.suffix_description j).1 s.L (Nat.le_refl _)
      rw [s.end_chain] at no
      apply iff_of_false _ no
      rintro ⟨i,h,e⟩
      exact diff s (by omega) s.period e
    rw [(s.suffix_description j).2 _ hi]
    constructor
    · rintro ⟨k,h,e⟩
      have := injO s (by omega) (by omega) e
      omega
    · intro he
      exact ⟨i-s.y,by omega,by rw [Nat.add_sub_of_le he.1]⟩
  · obtain ⟨y,_,e⟩ := second_copy t s ht gap j _ ⟨x,l,rfl⟩
    rw [e]
    simp [thinList]

theorem thin_clean (j : Nat) : (thinList t s j).Nodup := by
  have sz := s.size
  have := s.mass
  have : s.y=s.m-3*s.p := rfl
  unfold thinList
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (show (List.range (s.p-j)).Nodup from List.nodup_range)
  intro i k hi hk ne eq
  have a := List.mem_range.mp hi
  have b := List.mem_range.mp hk
  have e := injO s (by omega) (by omega) (Sum.inl.inj eq)
  exact ne (by omega)

theorem good_suffix (ht : t.L=1) (hs : s.L=1) (gap : s.B+1 < low t) :
    Channel.Descent (step t s) (R t s) (thinList t s 0)
      (List.replicate s.p (block (2*s.m))) := by
  have aux (k j : Nat) (e : j+k=s.p) :
      Channel.Descent (step t s) (R t s) (thinList t s j)
        (List.replicate k (block (2*s.m))) := by
    induction k generalizing j with
    | zero =>
      have h : thinList t s j = [] := by simp [thinList,show s.p-j=0 by omega]
      rw [h]; exact Channel.Descent.stop
    | succ k ih =>
      rw [List.replicate_succ]
      apply Channel.Descent.add (U:=thinList t s (j+1))
      · exact fun x _ => next_image t s x _
      · intro x r
        rw [thin_correct t s ht hs gap _ _ r,
          thin_correct t s ht hs gap _ _ (next_image t s _ _),Layout.tail,app]
      · simp only [thinList,List.length_map,List.length_range]; omega
      exact ih (j+1) (by omega)
  exact aux s.p 0 (Nat.zero_add _)

theorem short_avoider (ht : t.L=1) (hs : s.L=1) (gap : s.B+1 < low t) :
    Avoids (step t s) (Sum.inl (s.C 0)) s.witness := by
  intro x yes
  have h := (thin_correct t s ht hs gap s.p (step t s x a) ⟨x,rfl⟩).mpr yes
  simp [thinList] at h

end IntervalAvoidance.Relay

#print axioms IntervalAvoidance.Relay.thin_correct
#print axioms IntervalAvoidance.Relay.good_suffix
#print axioms IntervalAvoidance.Relay.short_avoider
