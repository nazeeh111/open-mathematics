import RAMPass

/-! A pathwise check on the list execution. Every successful or
failed symbol uses a deletion pass whose steps fit inside its row
allowance. The header and row maximum cover every magnitude the
pass visits, including coordinates of cells which survive. -/

namespace PalletLoading.Waste.RAM.Queue
open Word Lines

variable {a b n v W H : ℕ} {q : List Cell}

/-- The same left-to-right test as Queue.execute with explicit
accounting for the subroutine visits. The second field counts
scalar slots. The third field records the peak for all deletion
passes. -/
def walk (a b : ℕ) : List Letter → List Cell → ℕ → Bool × Trace
  | [], q, n => (decide (q=[] ∧ n=0),Trace.row 8 [0])
  | _::_, [], _ => (false,Trace.row 8 [0])
  | s::tail, z::zs, n =>
    let p := tile a b z s
    let r := visit p (z::zs)
    let t := r.stats.join (Trace.row 48 [0])
    if cost s≤n ∧ r.after+p.w*p.h=r.before then
      let g := walk a b tail r.cells (n-cost s)
      (g.1,t.join g.2)
    else (false,t)

theorem walk_answer (a b : ℕ) (w : List Letter) (q : List Cell) (n : ℕ) :
    (walk a b w q n).1=(read a b w q n).1 := by
  rw [← execute_eq]
  induction w generalizing q n with
  | nil => rfl
  | cons s w ih =>
    cases q with
    | nil => rfl
    | cons z zs =>
      rw [walk,execute]
      dsimp only
      split
      · exact ih _ _
      · rfl

theorem walk_cost (a b : ℕ) (w : List Letter) (q : List Cell) (n : ℕ) :
    (walk a b w q n).2.steps≤(read a b w q n).2.steps := by
  induction w generalizing q n with
  | nil =>
    change 8≤8*(q.length+1)
    omega
  | cons s w ih =>
    cases q with
    | nil => exact le_rfl
    | cons z zs =>
      let p := tile a b z s
      have stepCost := pass_budget (z::zs) p a b n s
      obtain ⟨l,u,v,_⟩ := visit_eq p (z::zs)
      rw [walk,read]
      dsimp only
      rw [show tile a b z s=p from rfl,v,u,l]
      split
      · exact Nat.add_le_add stepCost (ih _ _)
      · exact stepCost

theorem walk_peak (a b : ℕ) (w : List Letter)
    (rows : (read a b w q n).2.peak≤v) (cells : ∀ z∈q,z.1≤v ∧ z.2≤v) :
    (walk a b w q n).2.peak≤v := by
  induction w generalizing q n with
  | nil => exact Nat.zero_le _
  | cons s w ih =>
    cases q with
    | nil => exact Nat.zero_le _
    | cons z zs =>
      let p := tile a b z s
      obtain ⟨l,u,g,_⟩ := visit_eq p (z::zs)
      rw [walk]
      rw [read] at rows
      dsimp only at rows ⊢
      rw [show tile a b z s=p from rfl,g,u,l]
      rw [show tile a b z s=p from rfl] at rows
      have rest : ∀ i∈(z::zs).filter (keep p),i.1≤v ∧ i.2≤v :=
        fun z mem => cells z (List.mem_filter.mp mem).1
      split at rows
      · rename_i yes
        rw [if_pos yes]
        obtain ⟨first,tail⟩ := max_le_iff.mp rows
        exact max_le (max_le (path_peak a b n s first cells) (Nat.zero_le _)) (ih tail rest)
      · rename_i no
        rw [if_neg no]
        exact max_le (path_peak a b n s rows cells) (Nat.zero_le _)

theorem enumerate (W H : ℕ) :
    (sheet W H).length=W*H ∧ ∀ z∈sheet W H,z.1<W ∧ z.2<H := by
  constructor
  · rw [← count (sheet_sorted _ _),sheet_set,Finset.card_product,Finset.card_range,Finset.card_range]
  · intro z mem
    have cell := List.mem_toFinset.mpr mem
    rw [sheet_set,Finset.mem_product,Finset.mem_range,Finset.mem_range] at cell
    exact cell

theorem board_pass (a b W H : ℕ) (w : List Letter) (n : ℕ) :
    let L := sheet W H
    let g := walk a b w L n
    let r := read a b w L n
    g.1=r.1 ∧ g.2.steps≤r.2.steps ∧ g.2.peak≤max (max W H) r.2.peak := by
  refine ⟨walk_answer _ _ _ _ _,walk_cost _ _ _ _ _,walk_peak _ _ _ (le_max_right _ _) ?_⟩
  intro z hit
  have := (enumerate W H).2 z hit
  exact ⟨this.1.le.trans ((le_max_left _ _).trans (le_max_left _ _)),
    this.2.le.trans ((le_max_right _ _).trans (le_max_left _ _))⟩

#print axioms walk_answer
#print axioms walk_cost
#print axioms walk_peak
#print axioms board_pass
end PalletLoading.Waste.RAM.Queue
