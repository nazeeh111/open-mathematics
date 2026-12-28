import SegmentProof
import FirstCut

/-! Restrict the cut vector to the straight steps of a single interval.
The two endpoint steps are included. The endpoints of the path of
columns are i and j+1. No rank or index is changed. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y h : Nat}

def EqualOn (r : Road) (i j x y : Nat) :=
  ∀ h, i ≤ h → h ≤ j → r.straight h → r.wind x h = r.wind y h

def ConstantAt (r : Road) (i j x : Nat) :=
  ∀ h, i ≤ h → h ≤ j → r.straight h → r.wind x h = r.wind x i

def LowerConstant (r : Road) (i j x : Nat) :=
  ∀ h, i ≤ h → h ≤ j → r.straight h →
    r.wind x h = r.wind x i - if x ≤ h then 1 else 0

/-- The interval has the correct total descendant charge on its
own steps. Its original height at each step need not be the one
obtained by restarting the path at i. -/
structure Window (r : Road) (i j : Nat) : Prop where
  order : i ≤ j
  bound : j < r.len
  first : r.straight i
  last : r.straight j
  equal : r.EqualOn i j i (j+1)

/-- None of the upper cut values inside the window is zero after
taking successive differences in the restricted coordinates. -/
structure Raised (r : Road) (i j : Nat) : Prop extends Window r i j where
  clear : ∀ x, i < x → x ≤ j → ¬ r.ConstantAt i j x

theorem EqualOn.symm (e : r.EqualOn i j x y) : r.EqualOn i j y x :=
  fun _ a b s => (e _ a b s).symm

theorem EqualOn.narrow (e : r.EqualOn i j x y) (a : i ≤ k) (b : n ≤ j) :
    r.EqualOn k n x y :=
  fun _ u v s => e _ (Nat.le_trans a u) (Nat.le_trans v b) s

theorem EqualOn.shift (e : r.EqualOn i j x y) (s : r.straight i) (a : i ≤ j)
    (c : r.ConstantAt i j x) : r.ConstantAt i j y := by
  intro h u v f
  rw [← e h u v f, ← e i (Nat.le_refl _) a s]
  exact c h u v f

theorem Window.uniform (w : r.Window i j) (a : r.Active) :
    r.ConstantAt i j i ↔ r.UniformCuts i (j+1) := by
  have b := w.bound
  have l := w.order
  have f := w.first
  have c := (a i (by omega) f).1
  have g : 2 * r.wind i i = r.base i - r.level i := by
    rw [wind,crossing,if_neg (Nat.lt_irrefl i)]
    omega
  constructor
  · intro t h m n p
    have v := t h m (by omega) p
    have e := w.equal h m (by omega) p
    omega
  intro t h m n p
  have v := (t h m (by omega) p).1
  omega

theorem Window.support (w : r.Window i j) (d : r.Residual)
    (h : j+1-i < r.len) (c : r.ConstantAt i j i) :
    r.SegmentSupport i (j+1) :=
  d.support_block (Nat.le_succ_of_le w.order) w.bound h ((w.uniform d.active).mp c)

theorem Core.full_window (c : r.Core) : r.Raised 0 (r.len-1) := by
  have s := c.ends.1
  have b := c.bound
  have z : r.EqualOn 0 (r.len-1) 0 (r.len-1+1) := by
    rw [Nat.sub_add_cancel s]
    exact fun _ _ u _ => (wind_zero _ _).trans (wind_end (by omega)).symm
  refine ⟨⟨Nat.zero_le _,by omega,c.first,c.ends.2,z⟩,?_⟩
  intro x l u f
  apply c.nonempty l (by omega)
  intro h m p
  have t := c.index_eq m p (by omega : x≤r.len)
  have g := c.index_eq s c.first (by omega : x≤r.len)
  rw [f h (Nat.zero_le _) (by omega) p] at t
  rw [traceAt,if_neg (by omega),total_step,total] at g
  omega

theorem Raised.outer (w : r.Raised i j) (c : r.Core)
    (l : i < x) (u : x ≤ j)
    (v : ∀ k, i < k → k ≤ j → ¬ r.contains k x) :
    r.dir x = true ∧ r.LowerConstant i j x := by
  have b := w.bound
  have a := c.index_eq (by omega : i<r.len) w.first (by omega : x≤r.len)
  rw [traceAt,if_neg (by omega)] at a
  have d : ∀ h, i ≤ h → h ≤ j → r.straight h →
      r.wind x h + (if x ≤ h then r.lid x else 0) = r.wind x i := by
    intro h m n p
    have t := c.index_eq (by omega : h<r.len) p (by omega : x≤r.len)
    have e : total (r.around x) (h+1) = total (r.around x) (i+1) := by
      have r1 : ∀ k, i ≤ k → k ≤ j →
          total (r.around x) (k+1) = total (r.around x) (i+1) := by
        intro k
        induction k with
        | zero => intro g _; rw [show i=0 by omega]
        | succ k ik =>
          intro g h1
          by_cases q1 : i=k+1
          · rw [q1]
          rw [total_step,off_shadow (v _ (by omega) h1),Int.add_zero]
          exact ik (by omega) (by omega)
      exact r1 _ m n
    rw [traceAt,e] at t
    omega
  have f : r.dir x = true := by
    cases y : r.dir x
    · apply False.elim
      apply w.clear _ l u
      intro h m n p
      have e := d h m n p
      simpa [lid,y] using e
    rfl
  refine ⟨f,?_⟩
  intro h m n p
  have e := d h m n p
  rw [lid,if_pos f] at e
  omega

theorem Raised.pole (w : r.Raised i j) (c : r.Core) (l : i < j) :
    ∃ x, i < x ∧ x ≤ j ∧ r.dir x = true ∧ r.LowerConstant i j x := by
  let P := fun n => ∃ x, i < x ∧ x ≤ j ∧ r.lo x = n
  obtain ⟨_,⟨x,m,n,rfl⟩,g⟩ := pick_first P ⟨_,j,l,Nat.le_refl _,rfl⟩
  exact ⟨_,m,n,w.outer c m n (fun k a b t => g _ t.1 ⟨_,a,b,rfl⟩)⟩

#print axioms Core.full_window
#print axioms Raised.pole
end Morgan.Bank.Road
