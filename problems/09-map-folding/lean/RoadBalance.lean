import Road

/-! The turning count on a subpath can be obtained by probing the
earlier ranks with each new column. There is no metric hypothesis. -/
namespace Morgan.Bank.Road
open Sweep Comb Arches DiskWords

def chart (r : Road) : Board where
  x i := r.wall i false
  y i := r.wall i true
  s := ⟨r.len+1,r.dir,fun i => decide (r.wall i false < r.wall (i+1) false) == !r.face i⟩

def base (r : Road) (i : Nat) : Int := if r.dir i then 0 else 1

variable {r : Road} {i j k : Nat}

private theorem corner {x y a b : Nat} (p q : Bool)
    (l : x ≠ y) (h : a ≠ b) (u : x ≠ a) (v : x ≠ b) (w : y ≠ a) (z : y ≠ b)
    (s : Apart x y a b) (t : Apart x a y b)
    (f : (q == decide (b < a)) = !(p == decide (y < x))) :
    (if q then (0:Int) else 1) +
      2 * ((if p = decide (x > y) then (1:Int) else -1) * (bit a x - bit b x)) =
        (if p then (0:Int) else 1) +
        riseOf (glyph true p q (decide (x < a) == !decide (y < x))) := by
  unfold Apart inside at s t
  change (if q then (0:Int) else 1) +
      2 * ((if p = decide (y < x) then (1:Int) else -1) * (bit a x - bit b x)) = _
  cases p <;> cases q <;>
    by_cases e : y < x <;> by_cases d : b < a <;>
    simp [e,d] at f <;>
    by_cases m : x < a <;> simp [e,d,m,glyph,riseOf,bit] <;> (repeat' split) <;> omega

theorem Good.legal (g : r.Good) : r.chart.Legal := by
  constructor
  · intro i l
    have f := g.flip (show i < r.len by change i+1 < r.len+1 at l; omega)
    change (if r.dir (i+1) = r.face (i+1) then (1:Int) else -1) =
      -(if r.dir i = r.face i then (1:Int) else -1)
    unfold side at f
    revert f
    cases r.dir i <;> cases r.dir (i+1) <;> cases r.face i <;> cases r.face (i+1) <;> decide
  · intro i l
    change i+1 < r.len+1 at l
    have u : i < r.len := by omega
    have v : i ≤ r.len := by omega
    exact corner (r.dir i) (r.dir (i+1)) (g.ne v v (.inr (by decide)))
      (g.ne u u (.inr (by decide))) (g.ne v u (.inl (by omega))) (g.ne v u (.inl (by omega)))
      (g.ne v u (.inl (by omega))) (g.ne v u (.inl (by omega)))
      (g.seam v u (by omega)) (g.along u u rfl (.inr (by decide))) (g.flip u)
  intro i k hk hi p
  change i+1 < r.len+1 at hi
  have u : i < r.len := by omega
  have v : k < r.len := by omega
  exact exchange (g.along (a:=false) (b:=false) u v p.symm (.inl (by omega)))
    (g.along (a:=true) (b:=false) u v p.symm (.inl (by omega)))
    (g.ne (by omega) (by omega) (.inl (by omega)))
    (g.ne (by omega) (by omega) (.inl (by omega)))
    (g.ne (by omega) (by omega) (.inl (by omega)))
    (g.ne (by omega) (by omega) (.inl (by omega)))
    (g.ne (by omega) (by omega) (.inl (by omega)))
    (g.ne (by omega) (by omega) (.inl (by omega)))
    (g.ne (by omega) (by omega) (.inl (by omega)))
    (g.ne (by omega) (by omega) (.inl (by omega)))

theorem Good.quiet (g : r.Good) (hi : i ≤ r.len) (hj : j ≤ r.len)
    (e : i ≠ j) (h : ¬r.contains i j) : r.chart.probe i j = 0 := by
  have u := g.seam hi hj e
  have a := g.ne (a:=false) (b:=false) hi hj (.inl e)
  have b := g.ne (a:=false) (b:=true) hi hj (.inl e)
  have c := g.ne (a:=true) (b:=false) hi hj (.inl e)
  have d := g.ne (a:=true) (b:=true) hi hj (.inl e)
  unfold Apart inside at u
  unfold contains lo Road.hi at h
  simp only [Board.probe,chart,bit]
  split <;> split <;> omega

theorem Good.outer (g : r.Good) (h : r.root 0) : r.chart.exterior := by
  intro i hi l
  change i < r.len+1 at l
  exact g.quiet (by omega) (by omega) (by omega) (h _ (by omega))

theorem Good.empty (g : r.Good) (l : k ≤ r.len) (h : r.leaf k) :
    r.chart.load k = 0 := by
  suffices ∀ m, m ≤ k → total (r.chart.charges k) m = 0 from this k (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro t
    rw [total_step,ih (by omega),Board.charges,g.quiet l (by omega) (by omega) (h m (by omega))]
    omega

end Morgan.Bank.Road
