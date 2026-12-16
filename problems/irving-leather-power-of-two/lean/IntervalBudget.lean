import RankCode
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The convex interval budget directly from complete strict rankings

The events and their lines are the labels obtained from stable assignments
in RankSlots.lean. The argument does not assume a rotation representation.
For a family of events containing every intermediate label on each man's
line, all the women who ever enter can be assigned distinct first departing
men. A man changes to distinct women and cannot return to his first partner.
This proves the interval budget and the corresponding event-count bound.
-/

namespace IrvingLeather.RankHistory
open StableMarriage Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 1200000

variable {n : ℕ} (p : Profile n)
variable (X : Finset (Family n))

def touched := X.biUnion (actors p)

def women : Finset (Fin n) :=
  univ.filter fun w => ∃ C ∈ X, ∃ i, arrives p C i w

def onLine (i : Fin n) := X.filter fun C => i ∈ actors p C

/-- This local condition is implied by convexity in the order generated
    by the lines. In particular no global linear extension is needed. -/
def lineConvex : Prop :=
  ∀ i A B C, A ∈ onLine p X i → C ∈ onLine p X i →
    i ∈ actors p B → C ⊆ B → B ⊆ A → B ∈ X

def firstOn (i : Fin n) (C : Family n) : Prop :=
  C ∈ onLine p X i ∧ ∀ A ∈ onLine p X i, A ⊆ C

lemma first_exists {i : Fin n} (hi : i ∈ touched p X) :
    ∃ C, firstOn p X i C := by
  obtain ⟨A,hA,h⟩ := mem_biUnion.mp hi
  obtain ⟨C,hc,hmax⟩ := exists_max_image (onLine p X i) card
    ⟨A,mem_filter.mpr ⟨hA,h⟩⟩
  refine ⟨C,hc,?_⟩
  intro D hd
  rcases comparable (stable p) (row p i)
      (mem_filter.mp (mem_filter.mp hd).2).2
      (mem_filter.mp (mem_filter.mp hc).2).2 with he | he
  · exact he
  · rw [eq_of_subset_of_card_le he (hmax _ hd)]

lemma sameArrival {i w : Fin n} {A C : Family n}
    (ha : arrives p A i w) (hc : arrives p C i w) : A = C := by
  obtain ⟨μ,_,rfl,rfl⟩ := ha
  obtain ⟨ν,_,h,rfl⟩ := hc
  have e : row p i μ = row p i ν := by simp [row,h]
  ext ρ
  rw [in_enter, in_enter, e]

lemma noReturn {i w : Fin n} {A C : Family n}
    (ha : departs p A i w) (hc : arrives p C i w) : ¬ C ⊆ A := by
  obtain ⟨μ, hm, rfl,rfl⟩ := ha
  obtain ⟨ν, _, hv, rfl⟩ := hc
  have eq : row p i μ = row p i ν := by simp [row,hv]
  intro sub
  have mn := sub ((in_enter (stable p) (row p i) ν μ).mpr ⟨hm,eq.ge⟩)
  exact lt_irrefl _ ((in_leave _ _ _ _).mp mn).2

/-- If D is strictly earlier than a departure on i's line, the arrival
    of the departing woman occurs between D and this departure. -/
lemma previousSlot {i w : Fin n} {C D : Family n}
    (hc : departs p C i w) (hd : i ∈ actors p D) (earlier : ¬ D ⊆ C) :
    ∃ B, arrives p B i w ∧ i ∈ actors p B ∧ C ⊆ B ∧ B ⊆ D ∧ C.card < B.card := by
  obtain ⟨μ,hm,rfl,rfl⟩ := hc
  obtain ⟨hne,ν,hn,hD⟩ := (cut_iff _ _ _).mp (mem_filter.mp hd).2
  let B := enter (stable p) (row p i) μ
  have ranks : row p i ν ≤ row p i μ := by
    by_contra! gt
    apply earlier
    rw [← hD]
    intro σ hσ
    obtain ⟨hs,le⟩ := (in_enter _ _ _ _).mp hσ
    exact (in_leave _ _ _ _).mpr ⟨hs,gt.trans_le le⟩
  have sub : B ⊆ D := by
    rw [← hD]
    intro σ hσ
    obtain ⟨hs,le⟩ := (in_enter _ _ _ _).mp hσ
    exact (in_enter _ _ _ _).mpr ⟨hs,ranks.trans le⟩
  have properB : B ≠ stable p := by
    intro eq
    apply hne
    apply Subset.antisymm
    · rw [← hD]
      exact filter_subset _ _
    · exact eq ▸ sub
  have actor : i ∈ actors p B := mem_filter.mpr ⟨mem_univ _,
    (cut_iff _ _ _).mpr ⟨properB,μ,hm,rfl⟩⟩
  have contain : leave (stable p) (row p i) μ ⊆ B := by
    intro σ hσ
    obtain ⟨hs,lt⟩ := (in_leave _ _ _ _).mp hσ
    exact (in_enter _ _ _ _).mpr ⟨hs,lt.le⟩
  refine ⟨B, ⟨μ,hm,rfl,rfl⟩, actor, contain, sub, card_lt_card ⟨contain,?_⟩⟩
  intro rev
  have m : μ ∈ B := (in_enter _ _ _ _).mpr ⟨hm,le_rfl⟩
  exact lt_irrefl _ ((in_leave _ _ _ _).mp (rev m)).2

lemma firstWoman (eventsX : X ⊆ events p) (cv : lineConvex p X)
    {w : Fin n} (hw : w ∈ women p X) :
    ∃ i ∈ touched p X, ∃ C, firstOn p X i C ∧ departs p C i w := by
  let s := X.filter fun C => ∃ i, arrives p C i w
  obtain ⟨A,hA,hit⟩ := (mem_filter.mp hw).2
  obtain ⟨C,hc,best⟩ := exists_max_image s card ⟨A,mem_filter.mpr ⟨hA,hit⟩⟩
  obtain ⟨cx,old⟩ := mem_filter.mp hc
  obtain ⟨i,hi⟩ := (balance p (eventsX cx) w).mpr old
  have ai := (outgoing p (eventsX cx) i).mpr ⟨w,hi⟩
  have here : C ∈ onLine p X i := mem_filter.mpr ⟨cx,ai⟩
  refine ⟨i,mem_biUnion.mpr ⟨C,cx,ai⟩,C,⟨here,?_⟩,hi⟩
  intro D hd
  by_contra no
  obtain ⟨B,arr,act,lo,up,larger⟩ := previousSlot p hi (mem_filter.mp hd).2 no
  have bx := cv i D B C hd here act lo up
  exact (not_lt_of_ge (best B (mem_filter.mpr ⟨bx,i,arr⟩))) larger

theorem women_bound (eventsX : X ⊆ events p) (cv : lineConvex p X) :
    (women p X).card ≤ (touched p X).card := by
  have pick (w : Fin n) : ∃ i, w ∈ women p X →
      i ∈ touched p X ∧ ∃ C, firstOn p X i C ∧ departs p C i w := by
    by_cases mem : w ∈ women p X
    · obtain ⟨i,h⟩ := firstWoman p X eventsX cv mem
      exact ⟨i,fun _ => h⟩
    · exact ⟨w,fun h => (mem h).elim⟩
  choose f hf using pick
  refine card_le_card_of_injOn f (fun w hw => (hf w hw).1) ?_
  intro w hw w' hw' eq
  obtain ⟨C,c0,cw⟩ := (hf w hw).2
  obtain ⟨D,d0,dw⟩ := (hf w' hw').2
  rw [← eq] at d0 dw
  have e : C = D := Subset.antisymm (d0.2 _ c0.1) (c0.2 _ d0.1)
  rw [← e] at dw
  exact (row_unique p).1 cw dw

theorem line_budget (eventsX : X ⊆ events p) (cv : lineConvex p X)
    {i : Fin n} (hi : i ∈ touched p X) :
    (onLine p X i).card ≤ (touched p X).card - 1 := by
  obtain ⟨D,start⟩ := first_exists p X hi
  have dx := eventsX (mem_filter.mp start.1).1
  obtain ⟨w,old⟩ := (outgoing p dx i).mp (mem_filter.mp start.1).2
  have win : w ∈ women p X := mem_filter.mpr ⟨mem_univ _, D, (mem_filter.mp start.1).1,
    (balance p dx w).mp ⟨i,old⟩⟩
  have pick (C : Family n) : ∃ v, C ∈ onLine p X i → arrives p C i v := by
    by_cases mem : C ∈ onLine p X i
    · obtain ⟨cx,a⟩ := mem_filter.mp mem
      obtain ⟨v,h⟩ := (incoming p (eventsX cx) i).mp a
      exact ⟨v,fun _ => h⟩
    · exact ⟨i,fun h => (mem h).elim⟩
  choose f hf using pick
  have key : (onLine p X i).card ≤ ((women p X).erase w).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro C hc
      have arr := hf C hc
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,C,(mem_filter.mp hc).1,i,arr⟩⟩
      intro eq
      rw [eq] at arr
      exact noReturn p old arr (start.2 _ hc)
    · intro A ha C hc eq
      have arr := hf A ha
      rw [eq] at arr
      exact sameArrival p arr (hf C hc)
  rw [card_erase_of_mem win] at key
  have cap := women_bound p X eventsX cv
  omega

theorem interval_cost (eventsX : X ⊆ events p) (cv : lineConvex p X) :
    weight p X ≤ (touched p X).card * ((touched p X).card - 1) := by
  have sub {C : Family n} (h : C ∈ X) : actors p C ⊆ touched p X :=
    fun _ hi => mem_biUnion.mpr ⟨C,h,hi⟩
  calc
    weight p X = ∑ C ∈ X, ∑ i ∈ touched p X, if i ∈ actors p C then 1 else 0 := by
      apply sum_congr rfl
      intro C hc
      rw [← card_filter]
      congr 1
      ext i
      exact ⟨fun hi => mem_filter.mpr ⟨sub hc hi,hi⟩,fun hi => (mem_filter.mp hi).2⟩
    _ = ∑ i ∈ touched p X, (onLine p X i).card := by
      rw [sum_comm]
      simp only [onLine,card_filter]
    _ ≤ ∑ _i ∈ touched p X, ((touched p X).card - 1) :=
      sum_le_sum (fun _ hi => line_budget p X eventsX cv hi)
    _ = _ := by simp

theorem interval_size (eventsX : X ⊆ events p) (cv : lineConvex p X) :
    2*X.card ≤ (touched p X).card * ((touched p X).card - 1) := by
  have lower : (∑ _C ∈ X, 2) ≤ weight p X :=
    sum_le_sum (fun _ hc => event_size p (eventsX hc))
  simpa [Nat.mul_comm] using lower.trans (interval_cost p X eventsX cv)

theorem whole_cost :
    weight p (events p) ≤ n*(n-1) := by
  have cv : lineConvex p (events p) := fun i _ _ _ _ _ h _ _ =>
    (event_exists p _).mpr ⟨i,h⟩
  have h := interval_cost p (events p) Subset.rfl cv
  have s : (touched p (events p)).card ≤ n := by
    simpa using card_le_univ (touched p (events p))
  exact h.trans (Nat.mul_le_mul s (Nat.sub_le_sub_right s 1))

theorem whole_size :
    2*(events p).card ≤ n*(n-1) := by
  have cv : lineConvex p (events p) := fun i _ _ _ _ _ h _ _ =>
    (event_exists p _).mpr ⟨i,h⟩
  have h := interval_size p (events p) Subset.rfl cv
  have s : (touched p (events p)).card ≤ n := by
    simpa using card_le_univ (touched p (events p))
  exact h.trans (Nat.mul_le_mul s (Nat.sub_le_sub_right s 1))

theorem eight_events (q : Profile 8) : (events q).card ≤ 28 := by
  have := whole_size q
  omega

#print axioms previousSlot
#print axioms firstWoman
#print axioms women_bound
#print axioms line_budget
#print axioms interval_cost
#print axioms interval_size
#print axioms whole_cost
#print axioms whole_size
#print axioms eight_events

end
end IrvingLeather.RankHistory
