import Direct.RepeatCutLists
import Direct.RepeatPivotInfluence

/-!
# The two restrictions at a skipped question

Both functions are compared on the same uniform Boolean word. Writing the
original pins gives one restriction, and writing only the retained pins
gives the other. Replacing a free bit by a fresh answer costs half its
influence. The two ways of paying this cost give a minimum.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Prune
open Cut Pivot

variable {I : Type} {A F : Face I} {i : I} {b : Bool}

/-- Every pin of F is present with the same value in A. -/
def Under (F A : Face I) : Prop := ∀ j v, F j = some v → A j = some v

theorem Under.refl (F : Face I) : Under F F := fun _ _ h => h

theorem Under.fits (u : Under F A) {x : Input I} (h : Fits A x) : Fits F x :=
  fun j v e => h j v (u j v e)

theorem Under.free (u : Under F A) (h : A i = none) : F i = none := by
  cases e : F i with
  | none => rfl
  | some b => exact Option.noConfusion (h.symm.trans (u i b e))

/-- Use the supplied pins and leave the other coordinates of x alone. -/
def write (F : Face I) (x : Input I) : Input I := fun j => (F j).getD (x j)

theorem write_fits (F : Face I) (x : Input I) : Fits F (write F x) := by
  intro j v h
  simp [write,h]

theorem write_blank (x : Input I) : write blank x = x := rfl

def rest (f : Input I → Bool) (F : Face I) : Input I → Bool := fun x => f (write F x)

theorem rest_blank (f : Input I → Bool) : rest f blank = f := rfl

variable [DecidableEq I]

theorem Under.drop (u : Under F A) (h : A i = none) (b : Bool) :
    Under F (pin A i b) := by
  intro j v e
  have ne : j ≠ i := by rintro rfl; simp [u.free h] at e
  simpa [pin,ne] using u j v e

theorem Under.both (u : Under F A) (i : I) (b : Bool) :
    Under (pin F i b) (pin A i b) := by
  intro j v e
  by_cases ne : j = i
  · subst j
    simpa [pin] using e
  simpa [pin,ne] using u j v (by simpa [pin,ne] using e)

theorem write_pin (free : F i = none) (b : Bool) (x : Input I) :
    write (pin F i b) x = write F (endpoint i b x) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [write,pin,endpoint,free]
  simp [write,pin,endpoint,hj]

theorem write_endpoint (free : F i = none) (b : Bool) (x : Input I) :
    write F (endpoint i b x) = endpoint i b (write F x) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [write,endpoint,free]
  simp [write,endpoint,hj]

def fixBit (f : Input I → Bool) (i : I) (b : Bool) : Input I → Bool :=
  fun x => f (endpoint i b x)

theorem rest_pin (f : Input I → Bool) (free : F i = none) (b : Bool) :
    rest f (pin F i b) = fixBit (rest f F) i b := by
  funext x
  simp only [rest,write_pin free,fixBit]

variable [Fintype I]

def avg (h : Input I → ℚ) : ℚ :=
  (∑ x, h x) / Fintype.card (Input I)

theorem volume_pos (I : Type) [DecidableEq I] [Fintype I] :
    (0 : ℚ) < Fintype.card (Input I) := Nat.cast_pos.mpr Fintype.card_pos

theorem avg_add (h k : Input I → ℚ) :
    avg (fun x => h x + k x) = avg h + avg k := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_mono {h k : Input I → ℚ} (le : ∀ x, h x ≤ k x) : avg h ≤ avg k :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => le x) (volume_pos I).le

/-- Average after fixing the bit to each endpoint. -/
theorem avg_split (h : Input I → ℚ) (i : I) :
    avg (fun x => h (endpoint i false x)) + avg (fun x => h (endpoint i true x)) =
      2 * avg h := by
  have pair (x : Input I) :
      h (endpoint i false x) + h (endpoint i true x) = h x + h (Filter.flip i x) := by
    have first : endpoint i (x i) x = x := by
      funext j
      by_cases e : j = i <;> simp [endpoint,e]
    have other : endpoint i (!(x i)) x = Filter.flip i x := by
      funext j
      by_cases e : j = i <;> simp [endpoint,e,Filter.flip]
    cases e : x i
    · rw [e] at first other
      rw [first,show endpoint i true x = _ from other]
    · rw [e] at first other
      rw [first,show endpoint i false x = _ from other,add_comm]
  have eq := sum_congr (s₁ := univ) rfl fun x _ => pair x
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp] at eq
  rw [avg,avg,avg,← add_div,eq,two_mul,add_div]

def disagree (a b : Bool) : ℚ := if a ≠ b then 1 else 0

def dist (u g : Input I → Bool) : ℚ := avg fun x => disagree (u x) (g x)

theorem dist_card (u g : Input I → Bool) :
    dist u g = ((univ.filter fun x => u x ≠ g x).card : ℚ) / Fintype.card (Input I) := by
  simp only [dist,avg,disagree,sum_boole]

theorem dist_nonneg (u g : Input I → Bool) : 0 ≤ dist u g := by
  rw [dist_card]
  exact div_nonneg (Nat.cast_nonneg _) (volume_pos I).le

theorem dist_le_one (u g : Input I → Bool) : dist u g ≤ 1 := by
  rw [dist_card,div_le_iff₀ (volume_pos I),one_mul]
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans card_univ.le)

theorem dist_self (u : Input I → Bool) : dist u u = 0 := by
  simp [dist_card]

theorem dist_symm (u g : Input I → Bool) : dist u g = dist g u := by
  simp only [dist,disagree,ne_comm (a := u _)]

theorem dist_triangle (u v g : Input I → Bool) : dist u g ≤ dist u v + dist v g := by
  rw [dist,dist,dist,← avg_add]
  apply avg_mono
  intro x
  cases u x <;> cases v x <;> cases g x <;> norm_num [disagree]

theorem dist_split (u g : Input I → Bool) (i : I) :
    dist (fixBit u i false) (fixBit g i false) +
      dist (fixBit u i true) (fixBit g i true) = 2 * dist u g :=
  avg_split (fun x => disagree (u x) (g x)) i

/-- With a fair independent answer the expected restoration cost is
one half the probability of a changing edge. -/
theorem restore (u : Input I → Bool) (i : I) :
    dist (fixBit u i false) u + dist (fixBit u i true) u =
      dist (fixBit u i false) (fixBit u i true) := by
  rw [dist,dist,dist,← avg_add]
  apply congrArg avg
  funext x
  have self : fixBit u i (x i) x = u x := by
    apply congrArg u
    funext j
    by_cases e : j = i <;> simp [endpoint,e]
  cases e : x i
  · rw [e] at self
    rw [self]
    cases u x <;> cases fixBit u i true x <;> norm_num [disagree]
  · rw [e] at self
    rw [self]
    cases u x <;> cases fixBit u i false x <;> norm_num [disagree]

/-- Conditional influence on the face, using the two endpoints. -/
def influence (f : Input I → Bool) (F : Face I) (i : I) : ℚ :=
  dist (fixBit (rest f F) i false) (fixBit (rest f F) i true)

theorem dist_pin (f : Input I → Bool) (a : A i = none) (e : F i = none) :
    dist (rest f (pin A i false)) (rest f (pin F i false)) +
      dist (rest f (pin A i true)) (rest f (pin F i true)) =
        2 * dist (rest f A) (rest f F) := by
  simp only [rest_pin f a,rest_pin f e,dist_split]

/-- Only the original path consumes the skipped answer. The two triangle
inequalities pay the smaller of the original and retained influences. -/
theorem skip_loss (f : Input I → Bool) (a : A i = none) :
    dist (rest f (pin A i false)) (rest f F) +
      dist (rest f (pin A i true)) (rest f F) ≤
        2 * dist (rest f A) (rest f F) + min (influence f A i) (influence f F i) := by
  simp only [rest_pin f a,influence]
  let u := rest f A
  let g := rest f F
  rw [← min_add_add_left]
  refine le_min ?_ ?_
  · linarith only [dist_triangle (fixBit u i false) u g, dist_triangle (fixBit u i true) u g,
      restore u i]
  · linarith only [dist_triangle (fixBit u i false) (fixBit g i false) g,
      dist_triangle (fixBit u i true) (fixBit g i true) g,dist_split u g i,restore g i]

/-- When the output tree really branches, evaluate it on the retained
answers. Every further use of a pinned coordinate sees its specified bit. -/
def error (f : Input I → Bool) (F : Face I) (t : DT I) :=
  dist (rest f F) (rest t.run F)

theorem error_ask (f : Input I → Bool) (free : F i = none) (l r : DT I) :
    error f (pin F i false) l + error f (pin F i true) r =
      2 * error f F (.ask i l r) := by
  have low : rest (Tree.ask i l r).run (pin F i false) = rest l.run (pin F i false) := by
    funext x
    simp [rest,Tree.run,write,pin]
  have high : rest (Tree.ask i l r).run (pin F i true) = rest r.run (pin F i true) := by
    funext x
    simp [rest,Tree.run,write,pin]
  unfold error
  rw [← low,← high]
  simp only [rest_pin _ free,dist_split]

end Direct.Repetition.Prune
