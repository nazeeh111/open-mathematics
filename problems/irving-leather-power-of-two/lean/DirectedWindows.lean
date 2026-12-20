import ChainWindows

/-! Extension inequalities on selected chains. The parameter is one
less than the number of selected positions. Index each present extension
by the position it adds, with separate counts for the two directions. -/
namespace IrvingLeather.DirectedWindows
open Finset ChainWindows
open scoped Classical
noncomputable section
variable {α : Type} [PartialOrder α] [Fintype α]
  (c : ℕ → α) (chain : Monotone c)

include chain in
theorem loseRight {a i j : ℕ} (ai : a ≤ i) :
    L c a j \ L c a (j+1) ⊆ L c i j \ L c i (j+1) := by
  intro x hx
  obtain ⟨u,v⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨sub c chain ai le_rfl u,fun h => v ?_⟩
  exact (ChainWindows.mem c).mpr ⟨((ChainWindows.mem c).mp u).1,
    ((ChainWindows.mem c).mp h).2⟩

include chain in
theorem loseLeft {a b j : ℕ} (jb : j ≤ b) :
    L c (a+1) b \ L c a b ⊆ L c (a+1) j \ L c a j := by
  intro x hx
  obtain ⟨u,v⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨sub c chain le_rfl jb u,fun h => v ?_⟩
  exact (ChainWindows.mem c).mpr ⟨((ChainWindows.mem c).mp h).1,
    ((ChainWindows.mem c).mp u).2⟩

def Upper (U : ℕ → ℕ → Prop) :=
  ∀ {y g Y G}, y ≤ Y → g ≤ G → U y g → U Y G

def right (U : ℕ → ℕ → Prop) (d b : ℕ) :=
  (range d).filter fun k =>
    b+1 ≤ k ∧ U #(L c (k-(b+1)) k) #(L c (k-(b+1)) (k-1) \ L c (k-(b+1)) k)

def left (U : ℕ → ℕ → Prop) (d b : ℕ) :=
  (range d).filter fun k =>
    k+b+1 < d ∧ U #(L c k (k+b+1)) #(L c (k+1) (k+b+1) \ L c k (k+b+1))

include chain in
theorem extensions (U : ℕ → ℕ → Prop) (upper : Upper U) (d b : ℕ) :
    #(left c U d (b+1)) + #(right c U d (b+1)) ≤
      #(left c U d b) + #(right c U d b) := by
  apply Nat.add_le_add <;> apply card_le_card <;> intro k hk <;>
    obtain ⟨h,v,w⟩ := mem_filter.mp hk <;> refine mem_filter.mpr ⟨h,by omega,?_⟩
  · have m : k+b+1 ≤ k+(b+1)+1 := by omega
    exact upper (card_le_card (sub c chain le_rfl m))
      (card_le_card (loseLeft c chain m)) w
  · have m : k-(b+1+1) ≤ k-(b+1) := by omega
    have t := loseRight c chain (j := k-1) m
    rw [show k-1+1 = k by omega] at t
    exact upper (card_le_card (sub c chain m le_rfl)) (card_le_card t) w

theorem staircase (t : ℕ → ℕ) (h : Antitone t) :
    Upper (fun y g => t y ≤ g) := by
  intro y g Y G a b e
  exact (h a).trans (e.trans b)

/-- The two possible missing extensions, indexed by their directions. -/
def atEnds (d b t : ℕ) : Finset Bool :=
  univ.filter fun side =>
    b < d ∧ t ≤ if side then #(L c 0 b) else #(L c (d-1-b) (d-1))

include chain in
theorem missing (d b t : ℕ) : #(atEnds c d (b+1) t) ≤ #(atEnds c d b t) := by
  apply card_le_card
  intro side hs
  obtain ⟨hu,hd,he⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨hu,by omega,?_⟩
  cases side
  · exact he.trans (card_le_card (sub c chain (by omega) le_rfl))
  · exact he.trans (card_le_card (sub c chain le_rfl (by omega)))

/-- With at least two windows the two ends have distinct starts.
S is the set of starts of the prescribed link size. -/
theorem multiplicity (S : Finset ℕ) (k : ℕ) :
    (if 0 ∈ S then 1 else 0) + (if k ∈ S then 1 else 0) ≤
      #S + (if k = 0 then 1 else 0) := by
  have base {i : ℕ} (hi : i ∈ S) : 1 ≤ #S := card_pos.mpr ⟨i,hi⟩
  by_cases h : 0 ∈ S
  · have h1 := base h
    by_cases g : k ∈ S
    · by_cases e : k = 0
      · simp only [if_pos h, if_pos g, if_pos e]
        omega
      · have sub : ({k,0} : Finset ℕ) ⊆ S := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact g
          · rwa [mem_singleton.mp hz]
        have h2 := card_le_card sub
        rw [card_insert_of_not_mem (by simpa using e),card_singleton] at h2
        simp only [if_pos h, if_pos g, if_neg e]
        omega
    · simp only [if_pos h,if_neg g]
      omega
  · simp only [if_neg h, Nat.zero_add]
    split
    · exact (base (by assumption)).trans (Nat.le_add_right _ _)
    · exact Nat.zero_le _

/-- The old part of a later set lies in its intersection with the
current set. This gives the cumulative upper test. -/
theorem later {β : Type} (seen X Y : Finset β) (R cap : ℕ)
    (interval : seen ∩ Y ⊆ X ∩ Y)
    (budget : #(seen ∪ Y) ≤ R) (support : #(X ∩ Y) ≤ cap) :
    #Y ≤ R - #seen + cap := by
  have a := (card_le_card interval).trans support
  have h := card_union_add_card_inter seen Y
  omega

#print axioms extensions
#print axioms staircase
#print axioms missing
#print axioms multiplicity
#print axioms later
end
end IrvingLeather.DirectedWindows
