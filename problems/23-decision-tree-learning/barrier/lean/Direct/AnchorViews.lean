import Direct.BandPolynomial
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Reachable path patterns of an ordinary tree, including repeated tests. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I : Type} [DecidableEq I]

def mark (S : Finset I) (a : Input I) : Input I :=
  fun i => if i ∈ S then a i else false

def view (t : UniformBarrier.Tree I) (x : Input I) :=
  (t.tested x, mark (t.tested x) x)

abbrev Pattern (I : Type) := Finset I × Input I

theorem follow (t : UniformBarrier.Tree I) (x y : Input I) (h : Agrees (t.tested x) y x) :
    t.run y = t.run x ∧ t.tested y = t.tested x := by
  induction t with
  | leaf b => simp [UniformBarrier.Tree.run, UniformBarrier.Tree.tested]
  | ask i l r hl hr =>
    have same := h i (by simp [UniformBarrier.Tree.tested])
    cases b : x i with
    | false =>
      have c := hl fun j hj => h j (by simp [UniformBarrier.Tree.tested,b,hj])
      simp [UniformBarrier.Tree.run,UniformBarrier.Tree.tested,same,b,c.1,c.2]
    | true =>
      have c := hr fun j hj => h j (by simp [UniformBarrier.Tree.tested,b,hj])
      simp [UniformBarrier.Tree.run,UniformBarrier.Tree.tested,same,b,c.1,c.2]

theorem same_view (t : UniformBarrier.Tree I) (x y : Input I) :
    view t y = view t x ↔ Agrees (t.tested x) y x := by
  constructor
  · intro h i hi
    have a : t.tested y = t.tested x := congrArg Prod.fst h
    have b : mark (t.tested y) y = mark (t.tested x) x := congrArg Prod.snd h
    simpa [mark,a,hi] using congrFun b i
  intro h
  have q := (follow t x y h).2
  unfold view
  rw [q]
  congr 1
  funext i
  by_cases hi : i ∈ t.tested x
  · simp [mark,hi,h i hi]
  simp [mark,hi]

def prepend (i : I) (b : Bool) (p : Pattern I) : Pattern I :=
  (insert i p.1, fun j => if j = i then b else p.2 j)

theorem push_view (i : I) (l r : UniformBarrier.Tree I) (x : Input I) :
    view (.ask i l r) x = prepend i (x i) (view (if x i then r else l) x) := by
  cases q : x i <;> simp only [view, UniformBarrier.Tree.tested, prepend,q,Bool.false_eq_true,
    if_false, if_true, Prod.mk.injEq, true_and] <;>
    funext j <;> by_cases e : j = i
  all_goals first | subst j; simp [mark,q] | simp [mark,e]

variable [Fintype I]

def paths (t : UniformBarrier.Tree I) : Finset (Pattern I) := univ.image (view t)

theorem path_bound (t : UniformBarrier.Tree I) : (paths t).card ≤ t.leaves := by
  induction t with
  | leaf b =>
    have e : paths (.leaf b : UniformBarrier.Tree I) ⊆ {(∅,mark ∅ (fun _ => false))} := by
      intro p hp
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      simp [view,UniformBarrier.Tree.tested]
      funext i
      simp [mark]
    exact (card_le_card e).trans (by simp [UniformBarrier.Tree.leaves])
  | ask i l r hl hr =>
    have sub : paths (.ask i l r) ⊆
        (paths l).image (prepend i false) ∪ (paths r).image (prepend i true) := by
      intro p hp
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      rw [push_view]
      cases h : x i
      · exact mem_union_left _ (mem_image.mpr ⟨view l x,mem_image_of_mem _ (mem_univ x),rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨view r x,mem_image_of_mem _ (mem_univ x),rfl⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans hl) (card_image_le.trans hr)))

theorem path_iff {t : UniformBarrier.Tree I} {p : Pattern I} (h : p ∈ paths t) (x : Input I) :
    Agrees p.1 x p.2 ↔ view t x = p := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  rw [same_view]
  change Agrees (t.tested z) x (mark (t.tested z) z) ↔ _
  constructor <;> intro q i hi <;> simpa [mark,hi] using q i hi

theorem value_at {t : UniformBarrier.Tree I} {p : Pattern I} (h : p ∈ paths t) (x : Input I)
    (a : Agrees p.1 x p.2) : t.run x = t.run p.2 := by
  have q := (path_iff h p.2).mp fun _ _ => rfl
  exact (follow t p.2 x ((same_view t p.2 x).mp ((path_iff h x).mp a |>.trans q.symm))).1

end Direct.Anchor
