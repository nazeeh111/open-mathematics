import KernelRaw

/-! A second implementation of the binary verifier. Every step scans
the free cells directly, keeps both coordinate minima outside loops
over individual candidate cells, and tests inclusion by the change
in cardinality. Correctness covers all inputs, including bad codes. -/

namespace PalletLoading.Waste.Quick
open Word Finset Lines

variable {S T : Finset Cell} {a b n : ℕ}

/-- Each minimum is computed by a fold, avoiding deduplication of
the list of projected coordinates. -/
def next (S : Finset Cell) (h : S.Nonempty) : Cell :=
  let y := S.inf' h Prod.snd
  let row := S.filter fun z => z.2=y
  if r : row.Nonempty then (row.inf' r Prod.fst,y) else (0,y)

theorem next_eq (S : Finset Cell) (h : S.Nonempty) : next S h=first S h := by
  have y : S.inf' h Prod.snd=(first S h).2 := by
    change _ = (S.image Prod.snd).min' (h.image _)
    simp only [min'_eq_inf',inf'_image,Function.id_comp]
  have r : (S.filter fun z => z.2=(first S h).2).Nonempty :=
    ⟨first S h,mem_filter.mpr ⟨first_mem h,rfl⟩⟩
  unfold next
  rw [y]
  dsimp only
  rw [dif_pos r]
  refine Prod.ext ?_ rfl
  change _ = ((S.filter fun z => z.2=(first S h).2).image Prod.fst).min' (r.image _)
  simp only [min'_eq_inf',inf'_image,Function.id_comp]

def remove (S : Finset Cell) (p : Box) :=
  S.filter fun z => ¬ ((p.x≤z.1 ∧ z.1<p.x+p.w) ∧ (p.y≤z.2 ∧ z.2<p.y+p.h))

theorem remove_eq (S : Finset Cell) (p : Box) : remove S p=S \ p.cells := by
  ext z
  simp only [remove,mem_filter,mem_sdiff,Box.cells,Box.xs,Box.ys,mem_product,axis_mem]

theorem space (S : Finset Cell) (p : Box) :
    (remove S p).card+p.w*p.h=S.card ↔ p.cells ⊆ S := by
  have size : p.cells.card=p.w*p.h := by rw [Box.cells,Box.xs,Box.ys,card_product,axis_card,axis_card]
  rw [remove_eq,← size,card_sdiff_add_card]
  constructor
  · intro e
    have eq : S=S∪p.cells := eq_of_subset_of_card_le subset_union_left e.le
    exact (show p.cells ⊆ S∪p.cells from subset_union_right).trans (subset_of_eq eq.symm)
  · intro sub
    rw [union_eq_left.mpr sub]

def read (a b : ℕ) : List Letter → Finset Cell → ℕ → Bool
  | [], S, n => decide (S=∅ ∧ n=0)
  | s::tail, S, n =>
    if h : S.Nonempty then
      let p := tile a b (next S h) s
      let T := remove S p
      decide (cost s≤n ∧ T.card+p.w*p.h=S.card) && read a b tail T (n-cost s)
    else false

theorem read_eq (w : List Letter) (S : Finset Cell) (n a b : ℕ) :
    read a b w S n=Word.read a b w S n := by
  induction w generalizing S n with
  | nil => rfl
  | cons s tail ih =>
    rw [read,Word.read]
    split
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,next_eq,space,ih]
      rw [remove_eq]
    · rfl

def check (W H a b n K : ℕ) (word : List Letter) : Bool :=
  decide (0<a ∧ 0<b ∧ W*H=n*(a*b)+K ∧ word.length=n+K) &&
  read a b word (board W H).cells n

theorem check_eq (W H a b n K : ℕ) (word : List Letter) :
    check W H a b n K word=Word.check W H a b n K word := by
  rw [check,Word.check,read_eq]

def test (K : ℕ) (word : List Letter) : Outcome → Bool
  | .yes => decide (word=[])
  | .no => false
  | .search Q => check Q.W Q.H Q.a Q.b Q.n K word

def run (A B u v n : ℕ) (code : List Bool) : Bool :=
  match parse code with
  | none => false
  | some w => test (parameter A B u v n) w (kernel A B u v n)

theorem run_eq (A B u v n : ℕ) (code : List Bool) :
    run A B u v n code=verify A B u v n code := by
  unfold run verify
  cases parse code with
  | none => rfl
  | some w =>
    dsimp only
    cases kernel A B u v n <;> simp only [test,Outcome.read,check_eq]

#print axioms next_eq
#print axioms space
#print axioms read_eq
#print axioms run_eq
end PalletLoading.Waste.Quick
