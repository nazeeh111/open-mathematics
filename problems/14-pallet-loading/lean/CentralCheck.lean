import CentralCoeff
import Mathlib.Algebra.BigOperators.Fin

/-! From a coefficient certificate to the original grid predicate.
The list entries themselves give the grid coordinates. -/
namespace PalletLoading.Central
open Lines Grids

def total : List Piece → Coeff
  | [] => ⟨0,0,0,0⟩
  | p::ps => p.count.add (total ps)

def check : List Piece → Bool
  | [] => true
  | p::ps => (p.ready && p.inside) && (ps.all p.clear && check ps)

variable {ps : List Piece}

private theorem head {p : Piece} (h : check (p::ps)=true) :
    (p.ready=true ∧ p.inside=true) ∧ ((∀ q∈ps,p.clear q=true) ∧ check ps=true) := by
  simpa only [check,Bool.and_eq_true,List.all_eq_true] using h

theorem at_piece (h : check ps=true) (p : Piece) (hp : p∈ps) :
    p.ready=true ∧ p.inside=true := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with e|e
    · subst q
      exact (head h).1
    · exact ih (head h).2.2 e

theorem apart (h : check ps=true) (x y : ℕ) (i j : Fin ps.length) (ne : i≠j) :
    Apart ((ps.get i).rect x y) ((ps.get j).rect x y) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    obtain ⟨⟨r,_⟩,a,c⟩ := head h
    have left (t : Fin ps.length) : Apart (p.rect x y) ((ps.get t).rect x y) := by
      have w := List.get_mem ps t
      exact Piece.apart r (at_piece c _ w).1 (a _ w) x y
    refine Fin.cases ?_ (fun u => ?_) i ne
    · refine Fin.cases ?_ (fun v => ?_) j
      · exact fun bad => (bad rfl).elim
      · exact fun _ => left v
    · refine Fin.cases ?_ (fun v => ?_) j
      · intro _
        change Apart ((ps.get u).rect x y) (p.rect x y)
        rcases left u with l|l|l|l
        · exact Or.inr (Or.inl l)
        · exact Or.inl l
        · exact Or.inr (Or.inr (Or.inr l))
        · exact Or.inr (Or.inr (Or.inl l))
      · exact fun bad => ih c u v (fun same => bad (congrArg Fin.succ same))

theorem exact_sum (h : check ps=true) (x y : ℕ) :
    (∑ i : Fin ps.length, ((ps.get i).rect x y).w*((ps.get i).rect x y).h) =
    (total ps).val x y*(19*b x) := by
  induction ps with
  | nil => simp [total,Coeff.val]
  | cons p ps ih =>
    rw [total,Coeff.add_val,add_mul,← Piece.area (head h).1.1,
      ← ih (head h).2.2]
    exact Fin.sum_univ_succ (fun i : Fin (ps.length+1) =>
      (((p::ps).get i).rect x y).w*(((p::ps).get i).rect x y).h)

theorem certified (h : check ps=true) (x y : ℕ) :
    Cert (width.val x y) (height.val x y) 19 (b x) ps.length ((total ps).val x y*(19*b x)) := by
  refine ⟨Fin ps.length,inferInstance,fun i => (ps.get i).rect x y,
    by simp,fun i => Piece.aligned _ _ _,?_,apart h x y,(exact_sum h x y).ge⟩
  intro i
  have q := at_piece h _ (List.get_mem ps i)
  exact Piece.within q.1 q.2 x y

theorem nonempty_grids (h : check ps=true) (x y : ℕ) (p : Piece) (hp : p∈ps) :
    0<p.cols.val x y ∧ 0<p.rows x := Piece.positive (at_piece h _ hp).1 x y

#print axioms apart
#print axioms exact_sum
#print axioms certified
#print axioms nonempty_grids
end PalletLoading.Central
