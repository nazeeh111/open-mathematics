import Direct.Risk
import Direct.Compensate

/-! Build the balanced formula from the unique winner and isolate both
exceptional sets before the choice of any prediction partition. -/

open Finset UniformBarrier Direct.Slots
open scoped Classical
noncomputable section
namespace Direct.Windows

variable {m k : ℕ} [NeZero (m+m)]

def support (r : Rank m) (x : Input (Pos m)) :=
  if h : success r x then trace r x (Classical.choose h) else ∅

theorem support_eq {r : Rank m} {x : Input (Pos m)} {i : Side m} (h : wins r x i) :
    support r x = trace r x i := by
  have s : success r x := ⟨i,h⟩
  rw [support,dif_pos s,unique_winner (Classical.choose_spec s) h]

def winnerCert (r : Rank m) : Certificate (success r) (1001*(m+m)) where
  support := support r
  small x ok := by
    obtain ⟨i,w⟩ := ok
    rw [support_eq w]
    exact trace_bound w
  stable x ok y agree := by
    obtain ⟨i,w⟩ := ok
    rw [support_eq w] at agree
    obtain ⟨v,e⟩ := same_trace w agree
    exact ⟨⟨i,v⟩,by rw [support_eq v,support_eq w,e]⟩

abbrev width (m : ℕ) := 1002*(m+m)+1
abbrev Extra (m : ℕ) := Fin (width m)
abbrev Wire (m : ℕ) := Pos m ⊕ Extra m

def Keeps (r : Rank m) (G : Finset (Extra m)) (f : Input (Wire m) → Prop) :=
  ∀ x, success r (left x) → ¬guarded G (right x) → f x

/-- The guard and the formula use no graph parameters. -/
theorem construct (r : Rank m) (pos : 0 < k) (scale : m = 512*k) :
    ∃ G : Finset (Extra m), G.card = m ∧ ∃ f : Input (Wire m) → Prop,
      Nonempty (Certificate f (width m)) ∧ mass f * 2 = Fintype.card (Input (Wire m)) ∧
      Keeps r G f := by
  let b : Extra m := Fin.last _
  have many : m ≤ ((univ : Finset (Extra m)).erase b).card := by
    rw [card_erase_of_mem (mem_univ b),card_univ,Fintype.card_fin]
    unfold width
    omega
  obtain ⟨G,ok,size⟩ := exists_subset_card_eq many
  have out : b ∉ G := fun h => (mem_erase.mp (ok h)).1 rfl
  have fit : 1001*(m+m)+(G.card+1) ≤ Fintype.card (Extra m) := by
    rw [size,Fintype.card_fin]; unfold width; omega
  have good : Rare (success r) (G.card+1) := by
    refine (one_bad pos scale).weaken (by omega) ?_
    rintro x ⟨i,h⟩
    exact ⟨i,source_high h⟩
  obtain ⟨f,c,p,a⟩ := balance_switch (winnerCert r) b G out fit good
  rw [Fintype.card_fin] at c
  exact ⟨G,size,f,c,p,a⟩

def hazard (r : Rank m) (G : Finset (Extra m)) (x : Input (Wire m)) :=
  conflict r (left x) ∨ (anyRich (left x) ∧ guarded G (right x))

def exceptional (r : Rank m) (G : Finset (Extra m)) (x : Input (Wire m)) :=
  (anyRich (left x) ∨ burst r (left x)) ∨ guarded G (right x)

theorem safe {r : Rank m} (short : Short r) (pos : 0 < k) (scale : m = 512*k)
    {G : Finset (Extra m)} (size : G.card = m) :
    Rare (hazard r G) (m+m + 128*k) := by
  have a := (no_conflict short pos scale).lift (Extra m)
  have b := (one_bad pos scale).pair (guarded_rare G)
  unfold hazard
  exact Rare.union (a.weaken (by omega) fun _ h => h) (b.weaken (by omega) fun _ h => h)

theorem quiet {r : Rank m} (short : Short r) (pos : 0 < k) (scale : m = 512*k)
    {G : Finset (Extra m)} (size : G.card = m) :
    Rare (exceptional r G) (500*k) := by
  have a : Rare (fun x : Input (Pos m) => anyRich x ∨ burst r x) (600*k) :=
    Rare.union ((one_bad pos scale).weaken (by omega) fun _ h => h)
      ((no_spill short pos scale).weaken (by omega) fun _ h => h)
  have all : Rare (fun _ : Input (Pos m) => True) 0 := by simp [Rare,mass]
  have b := all.pair (guarded_rare G)
  unfold exceptional
  exact Rare.union ((a.lift (Extra m)).weaken (by omega) fun _ h => h)
    (b.weaken (by omega) fun _ h => ⟨trivial,h⟩)

end Direct.Windows
